# A record, version 2

A record is a directory with the stops of **one** run: `record.json`, `image.json`, `mem.bin`, and for each stop a `pagesN.bin` and a `liveN.bin`. Every address, register and length is a hexadecimal
string `"0x…"`; an address is the process's own, but a `vaddr` is the file's (the process has `base + vaddr`). An `int` is a JSON number. What could not be read is `null`.

**Memory.** `mem.bin` has pages of 4096 bytes, equal pages once; page 0 is all zeros. `pagesN.bin` has page numbers, each a little-endian `u32`. A region has `first`, the index in `pagesN.bin`
of its first page. The byte at `a` of a region is `mem[4096 * j + a % 4096]` with `j` the page number at the index `first + (a - start) / 4096`.

## `record.json`

- `version`: 2. `trace`: a name. `made_up`: `true` for a record of no process. `binary_sha256`. `argv`. `base`: the load address of the program.
- `libs`: `[{name, path, sha256, base, df_sites}]`. `df_sites`: `[{addr, op}]`, the instructions `std` and `cld` in the library's code, as `objdump` lists them.
- `imports`: `[{sym, slot, addr}]`: `slot` is the address of the GOT slot of `sym`, `addr` the function's address, `null` for a weak symbol that no library has. **`addr` does not come from
  the slot**: the recorder asks the loader (`dlsym`) in a process of its own with the same library file. The slot's content is only in the memory.
- `missed`: `[id]`, the stops that the run did not reach.
- `stops`: in the order of the run. All threads are stopped at each. A stop has:
  - `id` and `after`: names; `after` is `null`, or the stop from which on arrivals here are counted. The ids of a request are its place written out: `SYM@K`, and `:N`, `=`, `<AFTER` below.
  - `at`: `{sym, off, vaddr, directive, nth, same_thread, ret}`: the stop is before the instruction at `sym + off` runs, at the `nth` (int, from 1) arrival there, of all threads or
    (`same_thread`) of the thread of `after`. `directive` (int or `null`): its index in the ingested code of `sym`. `ret: true`: the return of the call whose entry is `after`: its thread, with
    RSP 8 above (`sym`, `off`, `directive` are `null`).
  - `tid` (int), `pc`: the thread that arrived. **The model state is of this thread.**
  - `threads`: `[{tid, fs_base, gs_base, rip, gpr, rflags, mxcsr, zmm, stack}]`, the arriving thread first, then in the order of their creation (the others only). `gpr` has the keys
    `rax rbx rcx rdx rsi rdi rbp rsp r8 … r15`. DF is bit 10 of `rflags` (bit 16, the debugger's, is cleared). `zmm`: 32 numbers of 512 bits. `stack`: `{lo, hi}`, the mapping that has
    RSP. A thread in the kernel shows its system call's registers.
  - `pages`: the name of `pagesN.bin`. `regions`: `[{start, end, perms, name, first}]`, ascending, all mappings; `perms` as in `/proc/PID/maps` (`rw-p`); `first`: `null` if there is no read
    permission, or for a page of the kernel. **Data memory of the model** is every byte of a region that can be read and is not executable; another byte is absent.
  - `heap`: `null`, or `{live, count, how}`: `live` names a file `liveN.bin` of `count` (int) pairs of little-endian `u64`, address and size, ascending: the blocks that the C library gave to the program's code and has not taken back, from a trace of the calls of the allocator.

## A request for stops

One JSON object a line, `{"id", "sym", "directive" or "off" (bytes: an int, or hexadecimal text), "nth", "after", "same_thread", "ret", "alone"}`; all but `id` can be left out (`nth` is 1, `same_thread`, `ret` and `alone` are `false`).
`alone`: from the stop `after` to this one the other threads stand still, as a scheduler may let them. The code between the two must not wait for another thread or for a lock: the run would not go on.

## `image.json`: the linked program, the same for each record of one binary

- `functions`: `[{sym, vaddr, size, sizes}]` in the order of `proverFunctions ++ proverFunctionsMore`. `sizes` has one hexadecimal digit for each directive of the ingested code that is no
  label, an alignment with no padding left out; the linker's thread-local pair has two.
- `tables`: `[{label, vaddr, bytes}]`, read-only data, `bytes` as hexadecimal text in the order of memory, cut where the next table starts. The bytes are the file's.
- `objects`: `[{vaddr, len, labels: [{label, off}]}]`, statics and relocated tables.
- `got`: `[{sym, vaddr}]`, the slots. `tls_index`: `[label]`, the `…@TLSLD` operands of accesses that the linker relaxed: they have no place in the file, and the layout's address `0`. `labels`: `[{label, vaddr}]`, the other names (`…@PLT`, `…@GOTPCREL`, functions outside the two lists).
  `dtpoff`: `[{label, off}]`, the operand of `label@DTPOFF`, modulo 2^64; the variable is at `fs_base + off`.
