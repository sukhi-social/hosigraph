#!/usr/bin/env python3
# SPDX-License-Identifier: BlueOak-1.0.0
"""libhosi with khana-rkt inside it: a database with no other process, driven from Python (ctypes).

    python3 -I hosigraph-abi/test/abi_racket.py PATH/TO/libhosi.so BUNDLE_DIR

libhosi is built with the cabal flag khana-racket (and a Racket built with -fPIC); BUNDLE_DIR is
what legacy/khana-rkt/scripts/bundle-racket.sh made from that Racket.  Opened with :khana [:racket BUNDLE_DIR],
the world is written, read and queried, from several threads at once; closed and opened again, it is
still there; and no process was started for any of it.  Exit status 0 if every check passed.
"""
import ctypes
import os
import re
import shutil
import sys
import tempfile
import threading

if len(sys.argv) != 3:
    sys.exit(__doc__)
LIB = ctypes.CDLL(sys.argv[1])
BUNDLE = os.path.abspath(sys.argv[2])

OK, ERR_APP = 0, 1
DONE = ctypes.CFUNCTYPE(None, ctypes.c_uint64, ctypes.c_int,
                        ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t, ctypes.c_void_p)
LIB.hosi_runtime_init.restype = ctypes.c_int
LIB.hosi_runtime_shutdown.restype = None
LIB.hosi_open.restype = ctypes.c_void_p
LIB.hosi_open.argtypes = [ctypes.c_char_p, ctypes.c_void_p]
LIB.hosi_close.restype = None
LIB.hosi_close.argtypes = [ctypes.c_void_p]
LIB.hosi_submit.restype = ctypes.c_int
LIB.hosi_submit.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_char_p, ctypes.c_size_t, DONE, ctypes.c_void_p]


class Answers:
    def __init__(self):
        self.cv = threading.Condition()
        self.got = {}
        self.cb = DONE(self._done)
        self.next = 0

    def _done(self, i, st, buf, n, ud):
        with self.cv:
            self.got[i] = (st, bytes(buf[:n]) if n else b"")
            self.cv.notify_all()

    def ask(self, c, body, timeout=120.0):
        with self.cv:
            self.next += 1
            i = self.next
        body = body.encode()
        r = LIB.hosi_submit(c, i, body, len(body), self.cb, None)
        if r != 0:
            raise AssertionError(f"submit refused ({r}): {body!r}")
        with self.cv:
            if not self.cv.wait_for(lambda: i in self.got, timeout):
                raise AssertionError(f"no answer in {timeout}s: {body!r}")
            return self.got.pop(i)


FAILED = []


def check(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    if not cond:
        FAILED.append(what)


def children():
    """The processes this one has started (none, if the khana is inside it)."""
    me = str(os.getpid())
    kids = []
    for p in os.listdir("/proc"):
        if p.isdigit():
            try:
                with open(f"/proc/{p}/stat") as f:
                    if f.read().rsplit(")", 1)[1].split()[1] == me:
                        kids.append(p)
            except OSError:
                pass
    return kids


SCHEMA = "{:p/id {:type :string :unique :identity} :p/name {:type :string} :p/age {:type :long}}"


def uri(d, bundle=BUNDLE):
    return ('{:dir "%s" :schema %s :config {:primary-key {:attr :p/id :type :string} :khana [:racket "%s"]}}'
            % (d, SCHEMA, bundle)).encode()


def main():
    check(LIB.hosi_runtime_init() == 0, "runtime starts")
    a = Answers()
    root = tempfile.mkdtemp(prefix="hosi-rkt-")
    d = os.path.join(root, "db")
    try:
        c = LIB.hosi_open(uri(d), None)
        check(bool(c), "open with :khana [:racket bundle]")

        st, body = a.ask(c, '{:op :write :args {:ops [[:create [:tmp 1] :p/id "frege"] [:create [:tmp 1] :p/name "Frege"]'
                            ' [:create [:tmp 1] :p/age 76] [:create [:tmp 2] :p/id "peano"] [:create [:tmp 2] :p/name "Peano"]]}}')
        check(st == OK and body.startswith(b"{:ok {:temps"), f"write: {body[:120]!r}")

        st, body = a.ask(c, '{:op :get-entities :args {:ids ["frege" "nobody"]}}')
        check(st == OK and b'"Frege"' in body and b"76" in body, f"get-entities: {body!r}")

        st, body = a.ask(c, '{:op :query-many :args {:queries [{:q "[:find ?n :where [?e :p/name ?n]]" :columns [[:raw]]}]}}')
        check(st == OK and b'"Frege"' in body and b'"Peano"' in body, f"query-many: {body!r}")

        st, body = a.ask(c, '{:op :write :args {:ops [[:create "frege" :p/age 77]] :when [[:holds "frege" :p/age 70]]}}')
        check(st == ERR_APP and b":conflict" in body, f"a write whose condition fails is a conflict: {body[:80]!r}")

        st, body = a.ask(c, '{:op :write :args {:ops [[:create "frege" :p/age "old"]]}}')
        check(st == ERR_APP, f"a value of the wrong type is refused: {body[:100]!r}")

        # many threads at once: each writes its own entity, then reads everyone's
        errors = []

        def worker(k):
            try:
                st, body = a.ask(c, '{:op :write :args {:ops [[:create [:tmp 1] :p/id "t%d"] [:create [:tmp 1] :p/age %d]]}}' % (k, k))
                if st != OK:
                    errors.append(body)
                for _ in range(20):
                    st, body = a.ask(c, '{:op :get-entities :args {:ids ["frege" "t%d"]}}' % k)
                    if st != OK or b'"Frege"' not in body:
                        errors.append(body)
            except Exception as e:   # noqa: BLE001
                errors.append(repr(e))
        ts = [threading.Thread(target=worker, args=(k,)) for k in range(8)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        check(not errors, f"8 threads write and read ({errors[:2]})")

        st, body = a.ask(c, '{:op :stats}')
        m = re.search(rb":khana-datoms (\d+)", body)
        check(st == OK and m and int(m.group(1)) > 0, f"stats: {body!r}")

        check(children() == [], "no process was started")
        LIB.hosi_close(c)
        check(os.path.isfile(os.path.join(d, "khana-rkt", "khana.redb")), "the khana is khana-rkt's file")

        c = LIB.hosi_open(uri(d), None)
        st, body = a.ask(c, '{:op :get-entities :args {:ids ["frege" "t3"]}}')
        check(st == OK and b'"Frege"' in body and b"3" in body, f"opened again, it is all there: {body!r}")
        st, body = a.ask(c, '{:op :rebuild-khana}')
        check(st == OK, f"rebuild-khana: {body!r}")
        st, body = a.ask(c, '{:op :query-many :args {:queries [{:q "[:find (count ?e) :where [?e :p/age _]]" :columns [[:raw]]}]}}')
        check(st == OK and b"9" in body, f"after a rebuild, 9 entities have an age: {body!r}")
        # the same bundle spelled another way is the Racket already running, not another one
        c2 = LIB.hosi_open(uri(os.path.join(root, "other"), os.path.join(BUNDLE, ".", "khana-rkt", "..")), None)
        st, body = a.ask(c2, '{:op :write :args {:ops [[:create [:tmp 1] :p/id "x"]]}}')
        check(st == OK, f"a second world, with the bundle spelled otherwise: {body[:100]!r}")
        LIB.hosi_close(c2)
        LIB.hosi_close(c)

        # a bundle that is not there is said to be missing
        bad = ('{:dir "%s" :config {:primary-key {:attr :p/id :type :string} :khana [:racket "%s"]}}'
               % (os.path.join(root, "db2"), os.path.join(root, "nowhere"))).encode()
        c = LIB.hosi_open(bad, None)   # the world opens behind the handle; what failed is the answer to each request
        check(bool(c), "open with a missing bundle gives a handle")
        if c:
            st, body = a.ask(c, '{:op :ping :args 1}')
            check(st != OK and body.startswith(b"{:error :backend-missing"), f"a missing bundle is refused as backend-missing: {body!r}")
            LIB.hosi_close(c)
    finally:
        LIB.hosi_runtime_shutdown()
        shutil.rmtree(root, ignore_errors=True)
    if FAILED:
        print(f"{len(FAILED)} failed")
        sys.exit(1)
    print("all passed")


main()
