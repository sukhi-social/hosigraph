module

public import Veil

/-!
# V6: a chunk moved to S3 (Veil)

TODO, "S3, against RustFS": after `seal`, put the chunk; data first, manifest last, so a crash leaves an object
nobody points at; compare size and sha256 before the manifest says "remote"; objects the manifest does not list
are cleaned (`list prefix`, then delete); when the store cannot be reached, `history` must fail, never return a
shorter list that looks complete.  One chunk, a bucket that can tear a put and go away, a crash anywhere, the local
copy that may go after the upload (the open question), and an orphan cleaner beside the uploader.

What the model found: that is not enough.  An object that is uploaded and verified but not yet in the manifest
is, to the cleaner, an orphan; the cleaner deletes it, the upload commits, and the manifest points at nothing
(`S3NoIntent.lost_while_uploading`).  The fix checked here: the upload first writes its intent into the manifest
("being uploaded"), and the cleaner leaves such an object alone; a crash drops the intent on open, and the
object becomes an orphan like any other.

`S3`: the chunk is never lost (`never_lost`: if the manifest says remote and the local copy is gone, the object
is the chunk), and no answer is short (`never_short`) (model check; invariants proved).  Each part is needed:

* `S3NoIntent`: no intent in the manifest (above).
* `S3ManifestFirst`: the manifest says remote before the check: a torn put, the local copy dropped, the chunk is
  gone (`lost_after_torn_put`).
* `S3CleanStale`: the cleaner deletes on the manifest as it was when it listed: an orphan from a crashed upload
  is listed, the upload is tried again and committed, and the cleaner deletes it (`lost_to_cleaner`).
* `S3ShortRead`: "cannot reach" taken as "not there": an answer that looks complete and is not
  (`short_answer`).

`reachable` is the bucket as a reader of the past finds it; only `readPast` looks at it.  The uploader's and the
cleaner's requests are not guarded by it: in an outage they would fail, which is the same as not taking the step,
and the model lets them succeed as well.  That only adds runs, so what is proved holds with them guarded too.  An
outage cancels nothing already done.
-/

veil module S3

individual onDisk : Bool       -- the chunk's local copy
individual obj : Nat           -- its object in the bucket: 0 none, 1 torn or wrong, 2 the chunk
individual pending : Bool      -- the manifest says "being uploaded" (the intent, written before the put)
individual verified : Bool     -- the uploader compared size and sha256 with the manifest (in memory)
individual remote : Bool       -- the manifest says "remote"
individual reachable : Bool    -- a reader can reach the bucket (see above)
individual cand : Bool         -- the orphan cleaner listed the object as one to delete
individual answer : Nat        -- a reader of the past: 0 none, 1 complete, 2 failed, 3 short (looks complete, is not)

#gen_state

after_init {
  onDisk := true
  obj := 0
  pending := false
  verified := false
  remote := false
  reachable := true
  cand := false
  answer := 0
}

action putOk {
  require pending
  obj := 2
  verified := false
}

action putTorn {
  require pending
  obj := 1
  verified := false
}

action verify {
  require pending
  require obj ≠ 0
  verified := obj = 2
}

-- The open question: after a verified upload, the local copy may go.
action dropLocal {
  require remote
  onDisk := false
}

action outage {
  reachable := false
}

action restore {
  reachable := true
}

-- A crash: the uploader is gone; on open, an intent with no uploader is dropped (its object is an orphan).
action crash {
  verified := false
  cand := false
  pending := false
}

-- Under the events lock: write the intent into the manifest, then put.
action startUpload {
  require ¬ remote
  require ¬ pending
  pending := true
}

-- The orphan cleaner: `list prefix`, and the manifest read now.
action cleanList {
  require obj ≠ 0
  cand := ¬ remote ∧ ¬ pending
}

-- Data first, manifest last: "remote" only after a verified upload.
action commit {
  require pending
  require verified
  remote := true
  pending := false
  verified := false
}

-- Delete, under the events lock, only if the manifest still neither lists it nor has an upload of it going on.
action cleanDelete {
  require cand
  if ¬ remote ∧ ¬ pending then
    obj := 0
  cand := false
}

-- A question about the past that needs the chunk: an unreachable bucket, or an object that is not there or
-- not right, fails the question.
action readPast {
  if remote ∧ ¬ onDisk then
    if reachable ∧ obj = 2 then
      answer := 1
    else
      answer := 2
  else
    answer := 1
}

invariant [remote_is_chunk] remote → obj = 2
invariant [remote_not_pending] remote → ¬ pending
invariant [verified_is_chunk] verified → obj = 2 ∧ pending
invariant [answer_le] answer ≤ 2
safety [never_lost] remote ∧ ¬ onDisk → obj = 2
safety [never_short] answer ≠ 3

set_option veil.smt.trust false
#gen_spec

#model_check { } { }

sat trace [read_from_bucket] {
  any 5 actions
  assert (remote ∧ ¬ onDisk ∧ reachable)
  readPast
  assert (answer = 1)
}

sat trace [fails_when_unreachable] {
  any 6 actions
  assert (remote ∧ ¬ onDisk ∧ ¬ reachable)
  readPast
  assert (answer = 2)
}

#check_invariants

end S3

veil module S3NoIntent

individual onDisk : Bool       -- the chunk's local copy
individual obj : Nat           -- its object in the bucket: 0 none, 1 torn or wrong, 2 the chunk
individual pending : Bool      -- the manifest says "being uploaded" (the intent, written before the put)
individual verified : Bool     -- the uploader compared size and sha256 with the manifest (in memory)
individual remote : Bool       -- the manifest says "remote"
individual reachable : Bool    -- a reader can reach the bucket (see above)
individual cand : Bool         -- the orphan cleaner listed the object as one to delete
individual answer : Nat        -- a reader of the past: 0 none, 1 complete, 2 failed, 3 short (looks complete, is not)

#gen_state

after_init {
  onDisk := true
  obj := 0
  pending := false
  verified := false
  remote := false
  reachable := true
  cand := false
  answer := 0
}

action putOk {
  require pending
  obj := 2
  verified := false
}

action putTorn {
  require pending
  obj := 1
  verified := false
}

action verify {
  require pending
  require obj ≠ 0
  verified := obj = 2
}

-- The open question: after a verified upload, the local copy may go.
action dropLocal {
  require remote
  onDisk := false
}

action outage {
  reachable := false
}

action restore {
  reachable := true
}

-- A crash: the uploader is gone; on open, an intent with no uploader is dropped (its object is an orphan).
action crash {
  verified := false
  cand := false
  pending := false
}

-- No intent in the manifest: the upload is known only to the uploader.
action startUpload {
  require ¬ remote
  require ¬ pending
  pending := true
}

action cleanList {
  require obj ≠ 0
  cand := ¬ remote
}

-- Data first, manifest last: "remote" only after a verified upload.
action commit {
  require pending
  require verified
  remote := true
  pending := false
  verified := false
}

action cleanDelete {
  require cand
  if ¬ remote then
    obj := 0
  cand := false
}

-- A question about the past that needs the chunk: an unreachable bucket, or an object that is not there or
-- not right, fails the question.
action readPast {
  if remote ∧ ¬ onDisk then
    if reachable ∧ obj = 2 then
      answer := 1
    else
      answer := 2
  else
    answer := 1
}

#gen_spec

sat trace [lost_while_uploading] {
  any 7 actions
  assert (remote ∧ ¬ onDisk ∧ obj ≠ 2)
}

end S3NoIntent

veil module S3ManifestFirst

individual onDisk : Bool       -- the chunk's local copy
individual obj : Nat           -- its object in the bucket: 0 none, 1 torn or wrong, 2 the chunk
individual pending : Bool      -- the manifest says "being uploaded" (the intent, written before the put)
individual verified : Bool     -- the uploader compared size and sha256 with the manifest (in memory)
individual remote : Bool       -- the manifest says "remote"
individual reachable : Bool    -- a reader can reach the bucket (see above)
individual cand : Bool         -- the orphan cleaner listed the object as one to delete
individual answer : Nat        -- a reader of the past: 0 none, 1 complete, 2 failed, 3 short (looks complete, is not)

#gen_state

after_init {
  onDisk := true
  obj := 0
  pending := false
  verified := false
  remote := false
  reachable := true
  cand := false
  answer := 0
}

action putOk {
  require pending
  obj := 2
  verified := false
}

action putTorn {
  require pending
  obj := 1
  verified := false
}

action verify {
  require pending
  require obj ≠ 0
  verified := obj = 2
}

-- The open question: after a verified upload, the local copy may go.
action dropLocal {
  require remote
  onDisk := false
}

action outage {
  reachable := false
}

action restore {
  reachable := true
}

-- A crash: the uploader is gone; on open, an intent with no uploader is dropped (its object is an orphan).
action crash {
  verified := false
  cand := false
  pending := false
}

-- Under the events lock: write the intent into the manifest, then put.
action startUpload {
  require ¬ remote
  require ¬ pending
  pending := true
}

-- The orphan cleaner: `list prefix`, and the manifest read now.
action cleanList {
  require obj ≠ 0
  cand := ¬ remote ∧ ¬ pending
}

-- The manifest says "remote" before the upload is checked.
action commit {
  require pending
  require obj ≠ 0
  remote := true
  pending := false
  verified := false
}

-- Delete, under the events lock, only if the manifest still neither lists it nor has an upload of it going on.
action cleanDelete {
  require cand
  if ¬ remote ∧ ¬ pending then
    obj := 0
  cand := false
}

-- A question about the past that needs the chunk: an unreachable bucket, or an object that is not there or
-- not right, fails the question.
action readPast {
  if remote ∧ ¬ onDisk then
    if reachable ∧ obj = 2 then
      answer := 1
    else
      answer := 2
  else
    answer := 1
}

#gen_spec

sat trace [lost_after_torn_put] {
  any 4 actions
  assert (remote ∧ ¬ onDisk ∧ obj ≠ 2)
}

end S3ManifestFirst

veil module S3CleanStale

individual onDisk : Bool       -- the chunk's local copy
individual obj : Nat           -- its object in the bucket: 0 none, 1 torn or wrong, 2 the chunk
individual pending : Bool      -- the manifest says "being uploaded" (the intent, written before the put)
individual verified : Bool     -- the uploader compared size and sha256 with the manifest (in memory)
individual remote : Bool       -- the manifest says "remote"
individual reachable : Bool    -- a reader can reach the bucket (see above)
individual cand : Bool         -- the orphan cleaner listed the object as one to delete
individual answer : Nat        -- a reader of the past: 0 none, 1 complete, 2 failed, 3 short (looks complete, is not)

#gen_state

after_init {
  onDisk := true
  obj := 0
  pending := false
  verified := false
  remote := false
  reachable := true
  cand := false
  answer := 0
}

action putOk {
  require pending
  obj := 2
  verified := false
}

action putTorn {
  require pending
  obj := 1
  verified := false
}

action verify {
  require pending
  require obj ≠ 0
  verified := obj = 2
}

-- The open question: after a verified upload, the local copy may go.
action dropLocal {
  require remote
  onDisk := false
}

action outage {
  reachable := false
}

action restore {
  reachable := true
}

-- A crash: the uploader is gone; on open, an intent with no uploader is dropped (its object is an orphan).
action crash {
  verified := false
  cand := false
  pending := false
}

-- Under the events lock: write the intent into the manifest, then put.
action startUpload {
  require ¬ remote
  require ¬ pending
  pending := true
}

-- The orphan cleaner: `list prefix`, and the manifest read now.
action cleanList {
  require obj ≠ 0
  cand := ¬ remote ∧ ¬ pending
}

-- Data first, manifest last: "remote" only after a verified upload.
action commit {
  require pending
  require verified
  remote := true
  pending := false
  verified := false
}

-- Delete what the listing found, on the manifest as it was then.
action cleanDelete {
  require cand
  obj := 0
  cand := false
}

-- A question about the past that needs the chunk: an unreachable bucket, or an object that is not there or
-- not right, fails the question.
action readPast {
  if remote ∧ ¬ onDisk then
    if reachable ∧ obj = 2 then
      answer := 1
    else
      answer := 2
  else
    answer := 1
}

#gen_spec

-- An upload crashes and leaves an orphan; the cleaner lists it; the retry commits; then the cleaner deletes.
sat trace [lost_to_cleaner] {
  startUpload
  putOk
  crash
  cleanList
  startUpload
  putOk
  verify
  commit
  assert (remote ∧ cand)
  cleanDelete
  dropLocal
  assert (remote ∧ ¬ onDisk ∧ obj ≠ 2)
}

end S3CleanStale

veil module S3ShortRead

individual onDisk : Bool       -- the chunk's local copy
individual obj : Nat           -- its object in the bucket: 0 none, 1 torn or wrong, 2 the chunk
individual pending : Bool      -- the manifest says "being uploaded" (the intent, written before the put)
individual verified : Bool     -- the uploader compared size and sha256 with the manifest (in memory)
individual remote : Bool       -- the manifest says "remote"
individual reachable : Bool    -- a reader can reach the bucket (see above)
individual cand : Bool         -- the orphan cleaner listed the object as one to delete
individual answer : Nat        -- a reader of the past: 0 none, 1 complete, 2 failed, 3 short (looks complete, is not)

#gen_state

after_init {
  onDisk := true
  obj := 0
  pending := false
  verified := false
  remote := false
  reachable := true
  cand := false
  answer := 0
}

action putOk {
  require pending
  obj := 2
  verified := false
}

action putTorn {
  require pending
  obj := 1
  verified := false
}

action verify {
  require pending
  require obj ≠ 0
  verified := obj = 2
}

-- The open question: after a verified upload, the local copy may go.
action dropLocal {
  require remote
  onDisk := false
}

action outage {
  reachable := false
}

action restore {
  reachable := true
}

-- A crash: the uploader is gone; on open, an intent with no uploader is dropped (its object is an orphan).
action crash {
  verified := false
  cand := false
  pending := false
}

-- Under the events lock: write the intent into the manifest, then put.
action startUpload {
  require ¬ remote
  require ¬ pending
  pending := true
}

-- The orphan cleaner: `list prefix`, and the manifest read now.
action cleanList {
  require obj ≠ 0
  cand := ¬ remote ∧ ¬ pending
}

-- Data first, manifest last: "remote" only after a verified upload.
action commit {
  require pending
  require verified
  remote := true
  pending := false
  verified := false
}

-- Delete, under the events lock, only if the manifest still neither lists it nor has an upload of it going on.
action cleanDelete {
  require cand
  if ¬ remote ∧ ¬ pending then
    obj := 0
  cand := false
}

-- A reader that takes "cannot reach" as "nothing there".
action readPast {
  if remote ∧ ¬ onDisk then
    if obj = 2 then
      if reachable then
        answer := 1
      else
        answer := 3
    else
      answer := 2
  else
    answer := 1
}

#gen_spec

sat trace [short_answer] {
  any 7 actions
  assert (answer = 3)
}

end S3ShortRead
