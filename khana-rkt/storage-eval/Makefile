# The storage evaluation: LMDB 1.0 and libmdbx on one workload (kv_eval.c),
# redb on the same (redb-eval/).  Point the paths at built copies of each.
LMDB ?= /tmp/claude-0/dl/lmdb/lmdb-1.0.2/libraries/liblmdb
MDBX ?= /tmp/claude-0/dl/lmdb/libmdbx

all: kv_eval_lmdb kv_eval_mdbx

kv_eval_lmdb: kv_eval.c
	$(CC) -O2 -DUSE_LMDB -I$(LMDB) -o $@ $< $(LMDB)/liblmdb.a -lpthread

kv_eval_mdbx: kv_eval.c
	$(CC) -O2 -DUSE_MDBX -I$(MDBX) -o $@ $< $(MDBX)/build/libmdbx.a -lpthread

clean:
	rm -f kv_eval_lmdb kv_eval_mdbx
