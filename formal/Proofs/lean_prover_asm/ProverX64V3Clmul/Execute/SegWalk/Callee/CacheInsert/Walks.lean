module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Checks
public meta import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Checks
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldInsert
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldInsert
public import ProverX64V3Clmul.Runtime.Ghost.Cfg

/-!
# The cache's insert (x86-64): the cuts and what each walk does

`HashMap<u64, u32>::insert(self, key, exponent)` (RDI, RSI, EDX; `ExecuteFoldInsert`) is run by walks from
cut to cut:

- `0`: five pushes, the key's hash (R12), the key in R14, the exponent in EBX; no room to grow into goes
  to `101` (`.LBB530_1`), `reserve_rehash`, back at `105`;
- `14` (`.LBB530_2`): the table's control bytes (RAX) and mask (RDX), the key's `h2` (ECX) in XMM0's
  bytes, `EMPTY` in XMM1's;
- `24` (`.LBB530_3`): a group (XMM2) at R12 of the probe, R8 its stride; `31` (`.LBB530_4`) a matching
  byte, `39` its bucket's key; `45` (`.LBB530_7`) no key in the group: the first special byte's bucket
  remembered (RSI, R9 one once it is); `54` (`.LBB530_10`) the group's `EMPTY` bytes;
- `68` (`.LBB530_5`): the key found, R11 its bucket;
- `71` (`.LBB530_13`): the slot's byte, a full one sent to `107` (`.LBB530_14`), the group at `ctrl`, and
  `111`; `75` (`.LBB530_15`) the slot's control byte written, `81` its mirror, the header, the key;
- `92` (`.LBB530_16`): the exponent written, the pops, `ret`.

Region 0 is the frame: the 56 bytes from 48 below the entry's RSP (a callee's return address, the five
pushes, the return address). Region 1 is the table's header (RDI, 32 bytes).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (Exp chk chkL ok xL withX body kS grpL emptyMask zE slotMask
  ctrlByte zFull lowBit allOf_of_chkL allOf_mono')
open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL)
open ProverX64V3Clmul.Execute.ExecuteFoldInsert (code)

@[expose] public section

/-- The walks' cuts. -/
def cuts : List Nat := [14, 24, 31, 39, 45, 54, 68, 71, 75, 81, 92, 101, 105, 107, 111]

/-- The insert's constant pool. -/
def poolLabel : Label := ".LCPI530_0"

/-- The cache's `reserve_rehash`. -/
def rehashLabel : Label :=
  "_RINvMs6_NtCs3BTM885nGDo_9hashbrown3rawINtB6_8RawTableTymEE14reserve_rehashNCINvNtB8_3map11make_hasherymINtNtCskADBYZwJmSU_4core4hash18BuildHasherDefaultNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4FoldEE0EB2w_"

/-! ## The states -/

/-- The entry. -/
def entryS : SState := withX (initRo [] [56, 32] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])
/-- The frame and the header. -/
def hdrS : SState := withX (initRo [] [56, 32] body)
/-- After `reserve_rehash`: the header in R15. -/
def backS : SState := withX (initRo [] [56, 32] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)])
/-- A group of the probe, region 2. -/
def grpS : SState :=
  withX (initRo [2] [56, 32, 16] body [] [] [(mkAdd64 (.reg .rax) (mkBin .and .W64 (.reg .r12) (.reg .rdx)), 2, 0)])
/-- A bucket's key, region 2. -/
def keyS : SState := withX (initRo [2] [56, 32, 8] body [] [] [(.reg .r13, 2, 16)])
/-- The slot's control byte, region 2. -/
def byteS : SState := withX (initRo [2] [56, 32, 1] body [] [] [(mkAdd64 (.reg .rax) (.reg .rsi), 2, 0)])
/-- The first group, region 2. -/
def fixS : SState := withX (initRo [2] [56, 32, 16] body [] [alignFact 2 16] [(.reg .rax, 2, 0)])
/-- The slot's control byte written, region 2. -/
def slotS : SState := withX (initRo [] [56, 32, 1] body [] [] [(mkAdd64 (.reg .rax) (.reg .rsi), 2, 0)])
/-- `-16` times the slot. -/
def slotOff : Sym := .un .neg .W64 (.bin .shl .W64 (.reg .rsi) (.lit 4))
/-- The mirror's byte, region 2; the slot's bucket, region 3; the pool, region 4, read-only. -/
def mirrorS : SState :=
  withX (initRo [4] [56, 32, 1, 16, 16] body [(poolLabel, 4)] [alignFact 4 16]
    [(mkAdd64 (.reg .rax) (.reg .r9), 2, -16), (mkAdd64 (.reg .rax) slotOff, 3, 16)])
/-- The entry's exponent, region 2. -/
def valS : SState :=
  withX (initRo [] [56, 32, 4] body [] [] [(mkAdd64 (.reg .rax) (mkBin .shl .W64 (.reg .r11) (.lit 4)), 2, 8)])

/-! ## Terms -/

/-- The registers the search keeps. -/
def keepR : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rbp, .r14]
/-- XMM0, XMM1. -/
def keepV : List (RegMm × List Sym) := [(.mm0, xL .mm0), (.mm1, xL .mm1)]

/-- No room to grow into. -/
def zRoom : SBool := .cmp .eq .W64 (.load 1 16 8) (.lit 0)
/-- The key's hash. -/
def hashS : Sym := .bin .xor .W64 (.bin .mulhi .W64 kS (.reg .rsi)) (.bin .mul .W64 kS (.reg .rsi))
/-- The pushes. -/
def saves : List (Nat × Reg64) := [(8, .rbx), (16, .r12), (24, .r13), (32, .r14), (40, .r15)]
/-- The key's `h2`. -/
def h2S : Sym := .bin .shr .W64 (.reg .r12) (.lit 57)
/-- XMM0 after `vpbroadcastb`. -/
def h2L : List Sym := mkLanes 2 fun _ ↦ rep8 (mkUn .trunc .W8 (.un .trunc .W32 h2S))
/-- The bucket of `M`'s lowest byte in the group at `p`. -/
def idxS (p M : Sym) : Sym := .bin .and .W64 (.bin .add .W64 p (.un .ctz .W32 M)) (.reg .rdx)
/-- The bucket's key is the key. -/
def zK : SBool := .cmp .eq .W64 (.reg .r14) (.load 2 0 8)
/-- `R10 - 1` on 32 bits, its 16 bits `and` R10's, R10 with its lowest bit cleared. -/
def rm1 : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .r10) (.lit 18446744073709551615))
def andLow : Sym := .bin .and .W16 rm1 (.reg .r10)
def zB : SBool := (SBool.cmp .eq .W16 andLow (.lit 0)).not
def clrLow : Sym := .un .trunc .W32 (.bin .merge .W16 rm1 andLow)
/-- A slot is remembered. -/
def zGot : SBool := .cmp .eq .W64 (.reg .r9) (.lit 1)
/-- XMM2's special bytes. -/
def spcM : Sym := movmskB 16 (xL .mm2)
def zS : SBool := .cmp .eq .W32 (.bin .and .W32 spcM spcM) (.lit 0)
/-- XMM2's `EMPTY` bytes. -/
def empM : Sym := movmskB 16 (cmpeqBLanes 2 (xL .mm2) (xL .mm1))
def zEm : SBool := .cmp .eq .W32 (.bin .and .W32 empM empM) (.lit 0)
/-- The next group: R12 and R8. -/
def n8S : Sym := .bin .add .W64 (.lit 16) (.reg .r8)
def n12S : Sym := .bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .r8) (.reg .r12))
def nextR : List (Reg64 × Sym) := [(.r8, n8S), (.r12, n12S)]

/-! ## The leaves -/

def entryE : List Exp :=
  let o := ok true 8 [.rbp] [] [(.rbx, .un .trunc .W32 (.reg .rdx)), (.r12, hashS), (.r14, .reg .rsi)]
    (saves.map fun q ↦ ⟨0, q.1, 8, .reg q.2⟩)
  [⟨[(zRoom, true)], .at 101, o⟩, ⟨[(zRoom, false)], .at 14, o⟩]

def callE : List Exp :=
  [⟨[], .call rehashLabel 105, ok false 0 [.rbx, .rbp, .r12, .r14] [] [(.rdi, .ptr 1 0), (.r15, .ptr 1 0)]
    [⟨0, 0, 8, .retAddr⟩]⟩]

def backE : List Exp := [⟨[], .at 14, ok true 8 [.rbx, .rbp, .r12, .r14] [] [] []⟩]

def startE : List Exp :=
  [⟨[], .at 24, ok true 8 [.rbx, .rbp, .r12, .r14] [(.mm0, h2L), (.mm1, onesL)]
    [(.rax, .load 1 0 8), (.rdx, .load 1 8 8), (.rcx, h2S), (.r8, .lit 0), (.r9, .lit 0)] []⟩]

def grpE : List Exp :=
  let o := ok true 8 (keepR ++ [.r8, .r9, .rsi]) (keepV ++ [(.mm2, grpL)])
    [(.r10, emptyMask), (.r12, .bin .and .W64 (.reg .r12) (.reg .rdx))] []
  [⟨[(zE, true)], .at 45, o⟩, ⟨[(zE, false)], .at 31, o⟩]

def bitE : List Exp :=
  [⟨[], .at 39, ok true 8 (keepR ++ [.r8, .r9, .rsi, .r10, .r12]) (keepV ++ [(.mm2, xL .mm2)])
    [(.r11, idxS (.reg .r12) (.reg .r10)),
      (.r13, .bin .sub .W64 (.reg .rax) (.bin .shl .W64 (idxS (.reg .r12) (.reg .r10)) (.lit 4)))] []⟩]

def keyE : List Exp :=
  let o := ok true 8 (keepR ++ [.r8, .r9, .rsi, .r12]) (keepV ++ [(.mm2, xL .mm2)]) [(.r10, clrLow)] []
  [⟨[(zK, true)], .at 68, ok true 8 (keepR ++ [.r11]) keepV [] []⟩,
    ⟨[(zB, true), (zK, false)], .at 31, o⟩, ⟨[(zB, false), (zK, false)], .at 45, o⟩]

def missE : List Exp :=
  [⟨[(zGot, true)], .at 54, ok true 8 (keepR ++ [.r8, .r9, .rsi, .r12]) (keepV ++ [(.mm2, xL .mm2)]) [] []⟩,
    ⟨[(zS, true), (zGot, false)], .at 24, ok true 8 keepR keepV ((.r9, .lit 0) :: nextR) []⟩,
    ⟨[(zS, false), (zGot, false)], .at 54, ok true 8 (keepR ++ [.r8, .r12]) (keepV ++ [(.mm2, xL .mm2)])
      [(.rsi, idxS (.reg .r12) spcM)] []⟩]

def empE : List Exp :=
  [⟨[(zEm.not, true)], .at 71, ok true 8 (keepR ++ [.rsi]) [] [] []⟩,
    ⟨[(zEm.not, false)], .at 24, ok true 8 (keepR ++ [.rsi]) keepV ((.r9, .lit 1) :: nextR) []⟩]

def hitE : List Exp := [⟨[], .at 92, ok true 8 keepR [] [(.r11, .un .neg .W64 (.reg .r11))] []⟩]

def byteE : List Exp :=
  [⟨[(zFull, true)], .at 107, ok true 8 (keepR ++ [.rsi]) [] [] []⟩,
    ⟨[(zFull, false)], .at 75, ok true 8 (keepR ++ [.rsi]) [] [(.r8, ctrlByte)] []⟩]

def fixE : List Exp := [⟨[], .at 111, ok true 8 keepR [] [(.rsi, .un .ctz .W32 slotMask)] []⟩]

def fixBE : List Exp := [⟨[], .at 75, ok true 8 (keepR ++ [.rsi]) [] [(.r8, ctrlByte)] []⟩]

def slotE : List Exp :=
  [⟨[], .at 81, ok true 8 (keepR ++ [.rsi]) []
    [(.r8, lowBit), (.r9, .bin .and .W64 (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551600)) (.reg .rdx))]
    [⟨2, 0, 1, .un .trunc .W8 (.reg .rcx)⟩]⟩]

def mirrorE : List Exp :=
  [⟨[], .at 92, ok true 8 keepR [] [(.r11, .un .neg .W64 (.reg .rsi))]
    [⟨3, 0, 8, .reg .r14⟩, ⟨1, 24, 8, .bin .sub .W64 (.load 1 24 8) (.load 4 8 8)⟩,
      ⟨1, 16, 8, .bin .sub .W64 (.load 1 16 8) (.reg .r8)⟩, ⟨2, 0, 1, .un .trunc .W8 (.reg .rcx)⟩]⟩]

def exitE : List Exp :=
  [⟨[], .ret (.load 0 48 8), ok false 56 [.rbp] [] (saves.map fun q ↦ (q.2, .load 0 q.1 8))
    [⟨2, 0, 4, .un .trunc .W32 (.reg .rbx)⟩]⟩]

end

public section

/-! ## The walks have them -/

set_option Elab.async false

/-- The walk from cut `i`. -/
@[expose] def wk (i : Nat) (S : SState) : Option (List Leaf) := run code (jumpTable code) cuts i S

theorem walk_entry : chk (wk 0 entryS) entryE = true := by decide +kernel
theorem walk_call : chk (wk 101 hdrS) callE = true := by decide +kernel
theorem walk_back : chk (wk 105 backS) backE = true := by decide +kernel
theorem walk_start : chk (wk 14 hdrS) startE = true := by decide +kernel
theorem walk_grp : chk (wk 24 grpS) grpE = true := by decide +kernel
theorem walk_bit : chk (wk 31 hdrS) bitE = true := by decide +kernel
theorem walk_key : chk (wk 39 keyS) keyE = true := by decide +kernel
theorem walk_miss : chk (wk 45 hdrS) missE = true := by decide +kernel
theorem walk_emp : chk (wk 54 hdrS) empE = true := by decide +kernel
theorem walk_hit : chk (wk 68 hdrS) hitE = true := by decide +kernel
theorem walk_byte : chk (wk 71 byteS) byteE = true := by decide +kernel
theorem walk_fix : chk (wk 107 fixS) fixE = true := by decide +kernel
theorem walk_fixB : chk (wk 111 byteS) fixBE = true := by decide +kernel
theorem walk_slot : chk (wk 75 slotS) slotE = true := by decide +kernel
theorem walk_mirror : chk (wk 81 mirrorS) mirrorE = true := by decide +kernel
theorem walk_exit : chk (wk 92 valS) exitE = true := by decide +kernel

/-- **A walk whose leaves are the expected ones** under the run `E`, whose bytes `env`'s regions are, the continuation
given for each. -/
theorem walk_exp [Host] {E : ProverAsm.Runtime.RunCfg} (hE : E.Ok) {k : Nat} {env : Env} (hp : Placed code k) {i : Nat} {S : SState} {es : List Exp}
    (hw : chk (wk i S) es = true) (hwf : env.WFRo)
    (hret : AllOf (fun e ↦ e.stop.RetOk env k) es) {st : MachineState}
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, E.Rd st.data.dmem (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      E.Wr st.data.dmem (b + BitVec.ofNat 64 i))
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun e ↦ ∀ S, e.ok S = true → ∀ st', Match env S st'.data →
      CondsOk env e.conds → e.stop.Ok env k st' → Eventually E.tr R st') es) :
    Eventually E.tr R st := by
  unfold chk at hw
  split at hw
  · rename_i lv hlv
    refine ProverAsm.Runtime.walkE hE hp hlv hwf (allOf_of_chkL hw ?_) hRd hWr hpc hm (allOf_of_chkL hw ?_)
    · exact allOf_mono' (fun e h _ _ ↦ h) hret
    · exact allOf_mono' (fun e h S hS st' ⟨h1, h2, h3⟩ ↦ h S hS st' h1 h2 h3) cont
  · cases hw

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
