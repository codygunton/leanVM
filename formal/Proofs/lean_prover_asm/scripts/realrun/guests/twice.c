/* The `main` of `twice.elf`, a second link of the pinned prover: `N` calls of one entry in one process, so a record can have a first call and a later one.
 * Usage: twice.elf prove|execute FLAT N. FLAT is an input as `guests.sh` writes it. It exits with the last status and writes nothing.
 *   clang -O1 -c twice.c && clang -pie -Wl,-z,relro,-z,now -o twice.elf twice.o prover.o -lpthread -lm -ldl
 * `prover.o`: the pinned assembly `prover-x86v3clmul.s`, assembled. */
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#define CAP ((size_t)1 << 24)
uint32_t leanvm_prover_prove(const uint64_t *input, uint64_t *output);
uint32_t leanvm_prover_execute(const uint64_t *input, uint64_t *output);
/* The recorder starts at the first call of this function. */
__attribute__((noinline, disable_tail_calls)) uint32_t wave0_call_entry(int execute, const uint64_t *input, uint64_t *output) {
  if (execute) return leanvm_prover_execute(input, output);
  return leanvm_prover_prove(input, output);
}
int main(int argc, char **argv) {
  struct stat s;
  int f = argc == 4 ? open(argv[2], O_RDONLY) : -1, execute = argc == 4 && !strcmp(argv[1], "execute");
  if (f < 0 || fstat(f, &s) || s.st_size < 192) return 126;
  uint64_t *in = mmap(0, (size_t)s.st_size, PROT_READ | PROT_WRITE, MAP_PRIVATE, f, 0);
  uint8_t *buf = mmap(0, CAP, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (in == MAP_FAILED || buf == MAP_FAILED) return 126;
  for (int i = 0; i < 16; i += 2)
    if (in[i]) in[i] += (uintptr_t)in;
  uint32_t status = 0;
  for (int n = atoi(argv[3]); n > 0; n--) {
    uint64_t out[4] = {(uintptr_t)buf, execute ? CAP / 8 : CAP, 7, 7};
    status = wave0_call_entry(execute, in, out);
  }
  return (int)status;
}
