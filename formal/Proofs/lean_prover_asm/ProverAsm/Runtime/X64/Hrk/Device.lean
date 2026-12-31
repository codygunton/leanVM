module

public import ProverAsm.Runtime.X64.Hrk.Open
public import ProverAsm.Runtime.X64.Hrk.PathTest
import all ProverAsm.Runtime.X64.Hrk.CalleeWalks

/-!
# The closure `Once::call` runs for `getrandom::DEVICE`

All its stack is within the stack of `DEVICE`'s initializer, entered at `mi`; `sa mi n` is the address `n` bytes below
the initializer's RSP. The closure is entered at `sa mi 176`; the initializer's locals it is handed are the 32 bytes at
`sa mi 48` (the descriptor's place, the error's slot at `sa mi 24`), and `Once::call`'s `OnceState` is at `sa mi 136`.

`dev_ok`: the closure opens `/dev/urandom` and returns with the descriptor stored and the state's word left `0`, or
with an error, not zero, in the slot, then with `open64`'s failure. The test of the path for a zero byte runs on vector
registers (`vec_ok`); with the image's bytes of its constant (`PathMaskAt`) it finds none, and its other branch, an error
that `open64` did not give, is not taken. The path's last three bytes there are the stack's: the test ignores them.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (Runs)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The address `n` bytes below the initializer's RSP. -/
def sa (mi : MachineData) (n : Nat) : BitVec 64 := rspOf mi - BitVec.ofNat 64 n

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {mi m m' : MachineData}

/-- A byte of the initializer's stack. -/
theorem sa_byte (hB : Base rt S σ mi) {n i : Nat} (hn : n ≤ S) (hi : i < n + 8) :
    (sa mi n + BitVec.ofNat 64 i).toNat = (rspOf mi).toNat - n + i ∧
      scratchRet mi S (sa mi n + BitVec.ofNat 64 i) := by
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  have h3 : (sa mi n).toNat = (rspOf mi).toNat - n := toNat_sub_of_le (by omega)
  have h4 : (sa mi n + BitVec.ofNat 64 i).toNat = (rspOf mi).toNat - n + i := by
    rw [toNat_add_of_lt (by omega), h3]
  refine ⟨h4, ?_⟩
  rw [scratchRet_iff h1 h2, h4]
  omega

theorem sa_nat (hB : Base rt S σ mi) {n : Nat} (hn : n ≤ S) : (sa mi n).toNat = (rspOf mi).toNat - n := by
  have h1 := hB.rt.1.1
  exact toNat_sub_of_le (by omega)

omit [Kraken.Labels] in
/-- A place in the stack from another. -/
theorem sa_add {n j : Nat} (hj : j ≤ n) : sa mi n + BitVec.ofNat 64 j = sa mi (n - j) := by
  unfold sa
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A word of the initializer's stack that a stretch does not write. -/
theorem sa_word (hB : Base rt S σ mi) {W0 W : BitVec 64 → Prop} {σ0 : RtState} (h0 : Run rt σ σ0 W0 mi m)
    (hr : Run rt σ0 σ' W m m') {n len v : Nat} (hn : n ≤ S) (hl : len ≤ n + 8) (h : WordAt m.dmem (sa mi n) len v)
    (hW : ∀ i < len, ¬ W (sa mi n + BitVec.ofNat 64 i)) : WordAt m'.dmem (sa mi n) len v :=
  hr.word h (fun i hi ↦
    let hs := (sa_byte hB hn (i := i) (by omega)).2
    h0.not_own (stackOk_mapped hB.rt.1 hs) (hB.rt.2.2.2.1 _ hs)) hW

/-- Bytes of the initializer's stack above a callee's. -/
theorem sa_off (hB : Base rt S σ mi) {W0 : BitVec 64 → Prop} (h0 : Run rt σ σ' W0 mi m) {n len j S' : Nat}
    (hn : n ≤ S) (hl : len ≤ n + 8) (hrsp : rspOf m = sa mi j) (hj : j + S' ≤ S) (hlt : n + 8 ≤ j) :
    Open.Off S' σ' m (sa mi n) len := by
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  refine ⟨fun i hi ↦ h0.kept _ (stackOk_mapped hB.rt.1 (sa_byte hB hn (i := i) (by omega)).2)
    (hB.rt.2.2.2.1 _ (sa_byte hB hn (i := i) (by omega)).2), ?_, fun i hi ↦ ?_⟩
  · unfold NoWrap
    rw [sa_nat hB hn]
    omega
  · obtain ⟨h3, h4⟩ := sa_byte hB hn (i := i) (by omega)
    refine ⟨h0.not_own (stackOk_mapped hB.rt.1 h4) (hB.rt.2.2.2.1 _ h4), fun hs ↦ ?_, fun hs ↦ (hB.stat_ok hs).2.2 h4⟩
    have h5 : (rspOf m).toNat = (rspOf mi).toNat - j := by rw [hrsp, sa_nat hB (by omega)]
    rw [scratchRet_iff (by omega) (by omega), h3, h5] at hs
    omega

end

/-- Part of a word. -/
theorem sub_word {d : DataMem} {a : BitVec 64} {V v o n N : Nat} (h : WordAt d a N V) (ho : o + n ≤ N)
    (hv : v < 256 ^ n) (he : ∀ i < n, V / 256 ^ (o + i) % 256 = v / 256 ^ i % 256) :
    WordAt d (a + BitVec.ofNat 64 o) n v :=
  wordAt_of_digits hv fun i hi ↦ by
    rw [addr_add, h.byte (by omega)]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    exact he i hi

end

namespace Dev

open ProverX64V3Clmul.Runtime.DeviceInit (code jumpTargets)

@[expose] public section

/-- **The closure's writes**: its stack, the initializer's locals, the descriptor, `OS_FUNCTIONS`, the state's word. -/
def Wd [Kraken.Labels] (S : Nat) (mi : MachineData) (p : BitVec 64) : Prop :=
  ((rspOf mi).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat - 176) ∨ InRange (sa mi 48) 32 p ∨
    InRange (la hrkDevice + 4#64) 4 p ∨ InRange (la hrkOsFunctions) 8 p ∨ InRange (sa mi 136) 4 p

/-- What the closure writes before its end: below its locals, `open_c`'s result, `OS_FUNCTIONS`. -/
def Wm [Kraken.Labels] (S : Nat) (mi : MachineData) (p : BitVec 64) : Prop :=
  ((rspOf mi).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat - 632) ∨ InRange (sa mi 224) 16 p ∨
    InRange (la hrkOsFunctions) 8 p

/-- **The closure's entry** `m1`, from the initializer's `mi`. -/
structure Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (mi m1 : MachineData) : Prop where
  base : Base rt S σ mi
  run : Run rt σ σ (fun p ↦ scratchRet mi S p ∨ Stat p) mi m1
  rsp : reg m1 .rsp = sa mi 176
  rdi : reg m1 .rdi = sa mi 32
  rsi : reg m1 .rsi = sa mi 136
  df : m1.df = false
  slot : WordAt m1.dmem (sa mi 48) 8 (la hrkDevice + 4#64).toNat
  err : WordAt m1.dmem (sa mi 40) 8 (sa mi 24).toNat
  cap : WordAt m1.dmem (sa mi 32) 8 (sa mi 48).toNat
  err0 : WordAt m1.dmem (sa mi 24) 8 0
  word : WordAt m1.dmem (sa mi 136) 4 0

/-- **The closure's return** `m2`: no error and the state's word `0`, or an error that is not zero, then with
`open64`'s failure. -/
def Post [Kraken.Labels] (V : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ : RtState) (mi m1 m2 : MachineData) :
    Prop :=
  (∃ σ', Run rt σ σ' (Wd S mi) m1 m2) ∧ Regs6 m1 m2 ∧ m2.df = false ∧
    ∃ w, WordAt m2.dmem (sa mi 136) 4 w ∧ (w = 0 ∧ WordAt m2.dmem (sa mi 24) 8 0 ∨
      ∃ v : BitVec 64, v ≠ 0#64 ∧ WordAt m2.dmem (sa mi 24) 8 v.toNat ∧ (PathMaskAt mi.dmem → OpenFailed V e))

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m1 : MachineData) : List (Nat × BitVec 64) :=
  [(432, reg m1 .rbx), (440, reg m1 .r14), (448, reg m1 .r15), (456, reg m1 .rbp), (464, (retOf m1).toBitVec)]

/-- The constants in the frame: the path `/dev/urandom` with its zero byte, and the options' fields. -/
def consts : List (Nat × Nat × Nat) :=
  [(8, 8, 7021803615734293551), (16, 4, 1836016750), (20, 1, 0), (392, 4, 0), (396, 4, 438), (400, 1, 1), (401, 1, 0), (402, 1, 0), (403, 1, 0), (404, 1, 0),
    (405, 1, 0)]

/-- The body's registers. -/
def Regs [Kraken.Labels] (mi m : MachineData) : Prop :=
  reg m .rsp = sa mi 632 ∧ reg m .rbp = sa mi 184 ∧ reg m .rbx = sa mi 136 ∧ reg m .r14 = sa mi 24 ∧
    reg m .r15 = la hrkDevice + 4#64 ∧ m.df = false

/-- **A state of the body**, the runtime at `σ`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (mi m1 : MachineData) (σ : RtState)
    (m : MachineData) : Prop where
  run : Run rt σ0 σ (Wd S mi) m1 m
  regs : Regs mi m
  saved : ∀ q ∈ saves m1, WordAt m.dmem (sa mi (640 - q.1)) 8 q.2.toNat
  cons : ∀ q ∈ consts, WordAt m.dmem (sa mi (640 - q.1)) q.2.1 q.2.2
  err0 : WordAt m.dmem (sa mi 24) 8 0
  word : WordAt m.dmem (sa mi 136) 4 0
  keep : reg m .r12 = reg m1 .r12 ∧ reg m .r13 = reg m1 .r13

/-- The walks' regions. -/
def regions [Kraken.Labels] (mi : MachineData) : List (BitVec 64 × Nat) :=
  [(sa mi 640, 472), (sa mi 48, 32), (la hrkDevice + 4#64, 4), (sa mi 136, 4)]

def env [Kraken.Labels] (mi m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m (regions mi ++ [(la ".LCPI1124_0", 16)]) (fun _ ↦ 0) ret with roRegions := [4] }

/-- The registers the return pops, by their place in the frame. -/
def pops : List (Reg64 × Nat) := [(.rbx, 432), (.r14, 440), (.r15, 448), (.rbp, 456)]

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {mi m1 m m' : MachineData} {ret : BitVec 64}

theorem dev_nat (hB : Base rt S σ0 mi) : NoWrap (la hrkDevice + 4#64) 4 ∧
    ∀ i < 4, Stat (la hrkDevice + 4#64 + BitVec.ofNat 64 i) := by
  have hw : (la hrkDevice, 8) ∈ hrkWrites := by simp [hrkWrites, getrandomStatics, hrkDevice]
  have hn := (hB.st _ hw).2.1
  have h : (la hrkDevice + 4#64).toNat = (la hrkDevice).toNat + 4 := by
    unfold NoWrap at hn
    exact toNat_add_of_lt (by simp only at hn; omega)
  refine ⟨by unfold NoWrap at hn ⊢; simp only at hn; omega, fun i hi ↦ ⟨_, hw, ?_⟩⟩
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_add]
  exact inRange_at hn (by simp only; omega)

theorem os_stat {p : BitVec 64} (h : InRange (la hrkOsFunctions) 8 p) : Stat p :=
  ⟨(la hrkOsFunctions, 8), by simp [hrkWrites], h⟩

/-- A part of the initializer's stack has no byte of `OS_FUNCTIONS`. -/
theorem os_sa (hB : Base rt S σ0 mi) {n len : Nat} (hn : n ≤ S) (hl : len ≤ n + 8) {p : BitVec 64} (h : InRange (sa mi n) len p) :
    ¬ InRange (la hrkOsFunctions) 8 p := by
  obtain ⟨i, hi, rfl⟩ := inRange_off h
  exact hB.os_scr (sa_byte hB hn (by omega)).2

/-- Nor has the descriptor. -/
theorem os_dev4 (hB : Base rt S σ0 mi) {p : BitVec 64} (h : InRange (la hrkDevice + 4#64) 4 p) : ¬ InRange (la hrkOsFunctions) 8 p := by
  obtain ⟨i, hi, rfl⟩ := inRange_off h
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_add]
  exact hB.os_dev (inRange_at (hB.st (la hrkDevice, 8) (by simp [hrkWrites, getrandomStatics, hrkDevice])).2.1 (by omega))

/-- The closure's writes are on the initializer's stack or a static's. -/
theorem Wd.ok (hB : Base rt S σ0 mi) (hS : 640 ≤ S) {p : BitVec 64} (h : Wd S mi p) : scratchRet mi S p ∨ Stat p := by
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  rcases h with h | h | h | h | h
  · left
    rw [scratchRet_iff h1 h2]
    omega
  · obtain ⟨i, hi, rfl⟩ := inRange_off h
    exact .inl (sa_byte hB (by omega) (by omega)).2
  · obtain ⟨i, hi, rfl⟩ := inRange_off h
    exact .inr ((dev_nat hB).2 i hi)
  · exact .inr (os_stat h)
  · obtain ⟨i, hi, rfl⟩ := inRange_off h
    exact .inl (sa_byte hB (by omega) (by omega)).2

theorem Wm.wd (hB : Base rt S σ0 mi) (hS : 640 ≤ S) {p : BitVec 64} (h : Wm S mi p) : Wd S mi p := by
  have h1 := hB.rt.1.1
  rcases h with h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_off h
    left
    rw [(sa_byte hB (by omega) (by omega)).1]
    omega
  · exact .inr (.inr (.inr (.inl h)))

/-- The whole run from the initializer's entry. -/
theorem all (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hr : Run rt σ0 σ (Wd S mi) m1 m) :
    Run rt σ0 σ (fun p ↦ scratchRet mi S p ∨ Stat p) mi m := he.run.trans (hr.mono fun _ hp ↦ hp.ok he.base hS)

/-- **A walk's environment is well formed.** -/
theorem env_wf (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hr : Run rt σ0 σ (Wd S mi) m1 m) : (env mi m ret).WFRo := by
  have hB := he.base
  have ha := all he hS hr
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  obtain ⟨hdn, hds⟩ := dev_nat hB
  have hro := hB.reg (la ".LCPI1124_0", 16) (by simp [hrkRegions, hrkReads, hrkImageReads])
  have hrd : ∀ i < 16, _ := fun i hi ↦ hB.read_ok (r := (la ".LCPI1124_0", 16)) (by simp [hrkReads, hrkImageReads]) hi
  have stk : ∀ {n len : Nat}, n ≤ S → len ≤ n + 8 → NoWrap (sa mi n) len := fun hn hl ↦ by
    unfold NoWrap
    rw [sa_nat hB hn]
    omega
  -- A part of the stack is apart from bytes off it.
  have sap : ∀ {n len : Nat} {b : BitVec 64} {l : Nat}, n ≤ S → len ≤ n + 8 → 0 < len → 0 < l → NoWrap b l →
      (∀ i < l, ¬ scratchRet mi S (b + BitVec.ofNat 64 i)) → Apart (sa mi n) len b l := fun hn hl h0 h0' hb h ↦
    apart_of_off h0 h0' (stk hn hl) hb fun i hi hin ↦ by
      obtain ⟨j, hj, hp⟩ := inRange_off hin
      exact h j hj (hp ▸ (sa_byte hB hn (by omega)).2)
  have hdo : ∀ i < 4, ¬ scratchRet mi S (la hrkDevice + 4#64 + BitVec.ofNat 64 i) := fun i hi ↦
    (hB.stat_ok (hds i hi)).2.2
  have two : ∀ {n len n' len' : Nat}, n ≤ S → n' ≤ S → n' + len ≤ n → Apart (sa mi n) len (sa mi n') len' :=
    fun hn hn' h ↦ by
      unfold Apart
      rw [sa_nat hB hn, sa_nat hB hn']
      omega
  refine wfRo_split (regions mi) [(la ".LCPI1124_0", 16)] rfl rfl (fun r hm ↦ ?_) ?_ fun w hw r hm ↦ ?_
  · simp only [regions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun i hi ↦ ha.kept _ (stackOk_mapped hB.rt.1 (sa_byte hB (by omega) (by simp only at hi; omega)).2)
        (hB.rt.2.2.2.1 _ (sa_byte hB (by omega) (by simp only at hi; omega)).2),
        stk (by omega) (by simp)⟩
    · exact ⟨fun i hi ↦ ha.kept _ (stackOk_mapped hB.rt.1 (sa_byte hB (by omega) (by simp only at hi; omega)).2)
        (hB.rt.2.2.2.1 _ (sa_byte hB (by omega) (by simp only at hi; omega)).2),
        stk (by omega) (by simp)⟩
    · exact ⟨fun i hi ↦ ha.kept _ (hB.stat_ok (hds i hi)).1 (hB.stat_ok (hds i hi)).2.1, hdn⟩
    · exact ⟨fun i hi ↦ ha.kept _ (stackOk_mapped hB.rt.1 (sa_byte hB (by omega) (by simp only at hi; omega)).2)
        (hB.rt.2.2.2.1 _ (sa_byte hB (by omega) (by simp only at hi; omega)).2),
        stk (by omega) (by simp)⟩
    · exact ⟨fun i hi ↦ ha.kept _ (hB.img.2.2.2.2.2.1 i hi) (hrd i hi).1, hro.1⟩
  · unfold regions
    refine .cons (fun q hq ↦ ?_) (.cons (fun q hq ↦ ?_) (.cons (fun q hq ↦ ?_) (.cons (fun q hq ↦ nomatch hq) .nil)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact two (by omega) (by omega) (by simp)
      · exact sap (by omega) (by simp) (by simp) (by simp) hdn hdo
      · exact two (by omega) (by omega) (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact sap (by omega) (by simp) (by simp) (by simp) hdn hdo
      · exact (two (by omega) (by omega) (by simp)).symm
    · rw [List.mem_singleton] at hq
      subst hq
      exact (sap (by omega) (by simp) (by simp) (by simp) hdn hdo).symm
  · rw [List.mem_singleton] at hm
    subst hm
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact sap (by omega) (by simp) (by simp) (by simp) hro.1 fun i hi ↦ (hro.2 i hi).1
    · exact sap (by omega) (by simp) (by simp) (by simp) hro.1 fun i hi ↦ (hro.2 i hi).1
    · refine apart_of_off (by simp) (by simp) hdn hro.1 fun i hi hin ↦ ?_
      obtain ⟨j, hj, hp⟩ := inRange_off hin
      exact (hrd j hj).2.2 (hp ▸ hds i hi)
    · exact sap (by omega) (by simp) (by simp) (by simp) hro.1 fun i hi ↦ (hro.2 i hi).1

omit [Kraken.Labels] in
theorem vlookup_mem {r : RegMm} {ls : List Sym} : ∀ {vs : List (RegMm × List Sym)}, vlookup r vs = some ls → (r, ls) ∈ vs
  | [], h => nomatch h
  | (r', ls') :: vs, h => by
    rw [vlookup] at h
    split at h
    · next hv =>
      cases hv
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (vlookup_mem h)

/-- **A walk's state holds**, `t` the known words. -/
theorem cut_match {regs : List (Reg64 × Sym)} {kn : List Write} {vs : List (RegMm × List Sym)}
    (hregs : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (env mi m ret)) regs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, m.dmem.get? ((env mi m ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (env mi m ret)) i))
    (hv : ∀ q ∈ vs, VecOk (env mi m ret) q.2 (m.zmms.get512 q.1)) :
    Match (env mi m ret) { init [472, 32, 4, 4, 16] regs [(".LCPI1124_0", 4)] with
      known := kn, roRegions := [4], vregs := vs } m :=
  { match_ofMachine_ro (m := m) (ro := [4]) (sregions := [472, 32, 4, 4, 16])
      (regions := regions mi ++ [(la ".LCPI1124_0", 16)]) (vars := fun _ ↦ 0) (ret := ret)
      (labels := [(".LCPI1124_0", 4)]) (by exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩) hregs ⟨rfl, trivial⟩
      (bounds := []) trivial (aliases := []) trivial with
    known := hk
    vregs := fun r ls h ↦ hv (r, ls) (vlookup_mem h) }

/-- The body's registers, as the cuts have them. -/
theorem regs_ok (h : Regs mi m) : AllOf (fun p : Reg64 × Sym ↦ m.regs.get64 p.1 = p.2.eval (env mi m ret))
    [(.rsp, .ptr 0 8), (.rbp, .ptr 0 456), (.rbx, .ptr 3 0), (.r14, .ptr 1 24), (.r15, .ptr 2 0)] :=
  ⟨h.1.trans (sa_add (n := 640) (j := 8) (by decide)).symm, h.2.1.trans (sa_add (n := 640) (j := 456) (by decide)).symm,
    h.2.2.1.trans (BitVec.add_zero _).symm, h.2.2.2.1.trans (sa_add (n := 48) (j := 24) (by decide)).symm,
    h.2.2.2.2.1.trans (BitVec.add_zero _).symm, trivial⟩

/-- A word of the first two regions, as a walk's state names it. -/
theorem kword {r o n b len : Nat} {v : Sym} {x : BitVec 64} (hb : (env mi m ret).base r = sa mi b) (ho : o ≤ b)
    (hv : v.eval (env mi m ret) = x) (h : WordAt m.dmem (sa mi (b - o)) n x.toNat) (_ : len = n) :
    ∀ i < n, m.dmem.get? ((env mi m ret).base r + BitVec.ofNat 64 (o + i)) =
      some (byteOf (v.eval (env mi m ret)) i) := by
  rw [hb, hv]
  rw [← sa_add ho] at h
  exact h.bytes

/-- **A stretch of the body.** -/
theorem Mid.next (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hM : Mid rt S σ0 mi m1 σ m)
    (hr : Run rt σ σ' (Wm S mi) m m') (hregs : Regs mi m')
    (hkeep : reg m' .r12 = reg m .r12 ∧ reg m' .r13 = reg m .r13) : Mid rt S σ0 mi m1 σ' m' := by
  have hB := he.base
  have h1 := hB.rt.1.1
  have ha := all he hS hM.run
  have key : ∀ {n len v : Nat}, n ≤ 632 → len ≤ n + 8 → (n + 8 ≤ 224 + 8 → n ≤ 208) → (224 < n → 224 + len ≤ n) →
      n ≠ 224 → WordAt m.dmem (sa mi n) len v → WordAt m'.dmem (sa mi n) len v := fun {n _ _} hn hl h2 h3 h4 h ↦
    sa_word hB ha hr (by omega) hl h fun i hi hw ↦ by
      obtain ⟨h5, h6⟩ := sa_byte hB (n := n) (i := i) (by omega) (by omega)
      rcases hw with hw | hw | hw
      · rw [h5] at hw
        omega
      · obtain ⟨j, hj, hp⟩ := inRange_off hw
        have := congrArg BitVec.toNat hp
        rw [h5, (sa_byte hB (n := 224) (i := j) (by omega) (by omega)).1] at this
        omega
      · exact (hB.stat_ok (os_stat hw)).2.2 h6
  refine ⟨hM.run.trans (hr.mono fun _ hp ↦ hp.wd hB hS), hregs, fun q hq ↦ ?_, fun q hq ↦ ?_,
    key (by decide) (by decide) (by decide) (by decide) (by decide) hM.err0,
    key (by decide) (by decide) (by decide) (by decide) (by decide) hM.word,
    hkeep.1.trans hM.keep.1, hkeep.2.trans hM.keep.2⟩
  · have := hM.saved q hq
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact key (by simp) (by simp) (by simp) (by simp) (by simp) this
  · have := hM.cons q hq
    simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact key (by simp) (by simp) (by simp) (by simp) (by simp) this

/-- A run from its writes. -/
theorem run_of (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hr : Run rt σ0 σ (Wd S mi) m1 m) {W : BitVec 64 → Prop}
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → Wd S mi p) (ho : OsStep m.dmem m'.dmem) :
    Run rt σ σ W m m' :=
  have ha := all he hS hr
  Run.of_writes ha.rtAt hk hs
    (fun p hp ↦ ha.not_own (he.base.wr_map ((hW p hp).ok he.base hS)) (he.base.wr_own ((hW p hp).ok he.base hS)))
    (fun p hp ↦ ha.kept p (he.base.wr_map ((hW p hp).ok he.base hS)) (he.base.wr_own ((hW p hp).ok he.base hS)))
    (fun l hl i hi h ↦ he.base.wr_got l hl i hi ((hW _ h).ok he.base hS)) ho

/-- The end's writes: the initializer's locals, the descriptor, the state's word. -/
theorem end_lim (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) {p : BitVec 64}
    (h : InLim (env mi m ret) [(1, 0, 32), (2, 0, 4), (3, 0, 4)] p) :
    InRange (sa mi 48) 32 p ∨ InRange (la hrkDevice + 4#64) 4 p ∨ InRange (sa mi 136) 4 p := by
  have hB := he.base
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  obtain ⟨q, hq, b, sz, hb, h4, h5⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> cases hb <;> simp only at h4 h5
  · refine .inl ?_
    rw [Sym.inRange_iff (by rw [sa_nat hB (by omega)]; omega)]
    omega
  · refine .inr (.inl ?_)
    rw [Sym.inRange_iff (dev_nat hB).1]
    omega
  · refine .inr (.inr ?_)
    rw [Sym.inRange_iff (by rw [sa_nat hB (by omega)]; omega)]
    omega

end

section
variable [Host] {N : MachineState → Prop} {On : MachineState → Prop} {V : Seen} {rt : Runtime} {R : Retries rt} {Cm : CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {S S0 : Nat} {σ0 σ σ' : RtState} {mi m1 m m' : MachineData}
  {e : BitVec 64} {k ko ki : Nat}

/-- What the closure's run reaches. -/
@[expose] def Goal (N : MachineState → Prop) (V : Seen) (e : BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (mi m1 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧ Post V e rt S σ0 mi m1 st.data) ∨ N st

/-- The body's state at a machine with the same registers and memory. -/
theorem Mid.same (hM : Mid rt S σ0 mi m1 σ m) (hr : m'.regs = m.regs) (hd : m'.dmem = m.dmem) (hf : m'.df = m.df) :
    Mid rt S σ0 mi m1 σ m' := by
  have hg : ∀ r, reg m' r = reg m r := fun r ↦ congrArg (·.get64 r) hr
  refine ⟨hM.run.congr hd, ?_, ?_, ?_, ?_, ?_, by rw [hg, hg]; exact hM.keep⟩
  · unfold Regs
    rw [hg, hg, hg, hg, hg, hf]
    exact hM.regs
  all_goals rw [hd]
  · exact hM.saved
  · exact hM.cons
  · exact hM.err0
  · exact hM.word

/-- **A walk of the body**, the error's slot `0`, `kn` the other known words. -/
theorem dwalk (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hM : Mid rt S σ0 mi m1 σ st.data) {i : Nat} {kn : List Write} {vs : List (RegMm × List Sym)} {lv : List Leaf}
    {cuts : List Nat} (hw : run code jumpTargets cuts i { bodyS vs with known := kn ++ (bodyS vs).known } = some lv) (j : Nat)
    (lim : List (Nat × Nat × Nat)) (hret : rets j lv = true) (hlim : lv.all (fun lf ↦ writesWithin lf.S lim) = true)
    (hpc : st.pc = Host.addrOf (k + i))
    (hk : ∀ w ∈ kn, ∀ i < w.n,
      st.data.dmem.get? ((env mi st.data (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (env mi st.data (Host.addrOf (k + j)).toBitVec)) i))
    (hv : ∀ q ∈ vs, VecOk (env mi st.data (Host.addrOf (k + j)).toBitVec) q.2 (st.data.zmms.get512 q.1))
    {Q : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (env mi st.data (Host.addrOf (k + j)).toBitVec) k st' →
      Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (env mi st.data (Host.addrOf (k + j)).toBitVec) lim) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine walk_run hp hw (env_wf he hS hM.run) (rets_ok hret rfl) hpc (cut_match (regs_ok hM.regs) (fun w hw ↦ ?_) hv) lim
    (fun lf hlf ↦ List.all_eq_true.mp hlim lf hlf) cont
  rcases List.mem_append.mp hw with hw | hw
  · exact hk w hw
  · have hw : w ∈ [(⟨1, 24, 8, .lit 0⟩ : Write)] := hw
    rw [List.mem_singleton] at hw
    subst hw
    exact kword (b := 48) (len := 8) (x := 0#64) rfl (by decide) rfl hM.err0 rfl

omit [Host] in
/-- Where the return finds each callee-saved register. -/
theorem pops_saves : ∀ q ∈ pops, (q.2, reg m1 q.1) ∈ saves m1 := fun q hq ↦ by
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp [saves]

omit [Host] in
theorem pops_all {r : Reg64} (h : calleeSaved r = true) : r = .r12 ∨ r = .r13 ∨ ∃ o, (r, o) ∈ pops := by
  cases r <;> simp_all [calleeSaved, pops]

/-- **The closure's end**, from a leaf that popped the caller's registers. -/
theorem end_ok (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hM : Mid rt S σ0 mi m1 σ m) {S1 : SState}
    {st : MachineState} {ret : BitVec 64} (hm : Match (env mi m ret) S1 st.data) (hk : Kept m.dmem st.data.dmem)
    (hs : SameOutside m.dmem st.data.dmem (InLim (env mi m ret) [(1, 0, 32), (2, 0, 4), (3, 0, 4)]))
    (hrsp : S1.reg .rsp = some (.ptr 0 472)) (hpops : AllOf (fun q ↦ S1.reg q.1 = some (.load 0 q.2 8)) pops)
    (hkeep : S1.reg .r12 = some (.reg .r12) ∧ S1.reg .r13 = some (.reg .r13))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 464 8).eval (env mi m ret)))
    (h : ∃ w, WordAt st.data.dmem (sa mi 136) 4 w ∧ (w = 0 ∧ WordAt st.data.dmem (sa mi 24) 8 0 ∨
      ∃ v : BitVec 64, v ≠ 0#64 ∧ WordAt st.data.dmem (sa mi 24) 8 v.toNat ∧ (PathMaskAt mi.dmem → OpenFailed V e))) :
    Eventually (step1 Host.exe) (Goal N V e rt S σ0 mi m1) st := by
  have ld : ∀ {o : Nat} {x : BitVec 64}, (o, x) ∈ saves m1 → o ≤ 640 →
      (Sym.load 0 o 8).eval (env mi m ret) = x :=
    fun {o x} h hle ↦ load_reg (a := sa mi (640 - o)) (sa_add hle) (hM.saved (o, x) h)
  have hle : ∀ q ∈ pops, q.2 ≤ 640 := by simp [pops]
  have pop := popped hm hpops (f := fun r ↦ m1.regs.get64 r) fun q hq ↦ ld (pops_saves q hq) (hle q hq)
  have hr : Run rt σ σ (Wd S mi) m st.data := run_of he hS hM.run hk (fun p hp ↦ hs p fun h ↦ hp
    ((end_lim he hS h).elim (.inr ∘ .inl) fun h ↦ h.elim (.inr ∘ .inr ∘ .inl) (.inr ∘ .inr ∘ .inr ∘ .inr)))
    (fun _ hp ↦ hp) (he.base.os_same hs fun p h ↦ (end_lim he hS h).elim (os_sa he.base (by omega) (by decide)) fun h ↦
      h.elim (os_dev4 he.base) (os_sa he.base (by omega) (by decide)))
  refine .done _ (.inl ⟨?_, ?_, ⟨σ, hM.run.trans hr⟩, fun r hr ↦ ?_,
    hm.df.trans hM.regs.2.2.2.2.2, h⟩)
  · rw [hpc, ld (o := 464) (x := (retOf m1).toBitVec) (by simp [saves]) (by simp)]
    exact Int64.ofBitVec_toBitVec _
  · have h : st.data.regs.get64 .rsp = _ := hm.regs .rsp _ hrsp
    simp only [Sym.eval] at h
    refine h.trans ?_
    rw [show rspOf m1 = _ from he.rsp]
    show sa mi 640 + BitVec.ofNat 64 472 = sa mi 176 + BitVec.ofNat 64 8
    rw [sa_add (by decide), sa_add (by decide)]
  · rcases pops_all hr with rfl | rfl | ⟨o, ho⟩
    · exact (hm.regs .r12 _ hkeep.1).trans hM.keep.1
    · exact (hm.regs .r13 _ hkeep.2).trans hM.keep.2
    · exact pop (_, o) ho

/-- The regions the code only reads are not empty. -/
theorem reads_pos {r : BitVec 64 × Nat} (hr : r ∈ hrkReads) : 0 < r.2 := by
  simp only [hrkReads, hrkImageReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with ((rfl | rfl) | ⟨l, -, rfl⟩) | (rfl | rfl | rfl | rfl) <;> simp

/-- **`open_c`'s precondition** at its call `m'`, from the body's state `m`. -/
theorem open_pre (he : Pre rt S σ0 mi m1) (hS : 640 + (80 + S0) ≤ S) (hM : Mid rt S σ0 mi m1 σ m)
    (hr : Run rt σ σ (Wm S mi) m m') (hrsp : reg m' .rsp = sa mi 640) (hdi : reg m' .rdi = sa mi 224)
    (hsi : reg m' .rsi = sa mi 632) (hdx : reg m' .rdx = sa mi 248) (hdf : m'.df = false)
    (hcons : ∀ q ∈ consts, WordAt m'.dmem (sa mi (640 - q.1)) q.2.1 q.2.2) : Open.Pre rt (80 + S0) σ m' := by
  have hB := he.base
  have hS' : 640 ≤ S := by omega
  have h1 := hB.rt.1.1
  have ha := (all he hS' hM.run).trans (hr.mono fun _ hp ↦ (hp.wd hB hS').ok hB hS')
  have hstk : ∀ {i : Nat}, i < 16 → scratchRet mi S (sa mi 224 + BitVec.ofNat 64 i) := fun hi ↦
    (sa_byte hB (by omega) (by omega)).2
  have hb := hB.step ha (fun _ hp ↦ hp) (j := 640) hrsp hS (by decide) hdf
  have off : ∀ {n len : Nat}, n ≤ 632 → len ≤ n + 8 → Open.Off (80 + S0) σ m' (sa mi n) len := fun hn hl ↦
    sa_off hB ha (by omega) hl hrsp hS (by omega)
  refine ⟨hb, by rw [hdi]; exact off (by decide) (by decide), ?_, fun r hm ↦ ?_,
    by rw [hdx]; exact off (by decide) (by decide), ?_, fun q hq ↦ ?_,
    by rw [hsi]; exact off (by decide) (by decide), ?_⟩
  · rw [hdi]
    intro l hl i hi hin
    obtain ⟨j, hj, hp⟩ := inRange_off hin
    exact hB.rt.2.2.2.2.2 l hl i hi (hp ▸ hstk hj)
  · rw [hdi]
    refine apart_of_off (by decide) (reads_pos hm) (off (n := 224) (len := 16) (by decide) (by decide)).2.1
      (hb.reg r (List.mem_append_right _ hm)).1 fun i hi hin ↦ ?_
    obtain ⟨j, hj, hp⟩ := inRange_off hin
    exact (hB.read_ok hm hj).2.1 (hp ▸ hstk hi)
  · rw [hdi, hdx]
    unfold Apart
    rw [sa_nat hB (by omega), sa_nat hB (by omega)]
    omega
  · rw [hdx]
    simp only [Open.optWords, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [sa_add (by simp)]
    · exact hcons (392, 4, 0) (by simp [consts])
    · exact hcons (396, 4, 438) (by simp [consts])
    · exact hcons (400, 1, 1) (by simp [consts])
    · exact hcons (401, 1, 0) (by simp [consts])
    · exact hcons (402, 1, 0) (by simp [consts])
    · exact hcons (403, 1, 0) (by simp [consts])
    · exact hcons (404, 1, 0) (by simp [consts])
    · exact hcons (405, 1, 0) (by simp [consts])
  · rw [hsi]
    have key : ∀ {o n v : Nat}, (o, n, v) ∈ consts → 8 ≤ o → o ≤ 640 → ∀ i < n,
        m'.dmem.get? (sa mi 632 + BitVec.ofNat 64 (o - 8 + i)) = some (UInt8.ofNat (v / 256 ^ i)) :=
      fun {o n v} hq h8 ho i hi ↦ by
        rw [← addr_add, sa_add (n := 632) (j := o - 8) (by omega), show 632 - (o - 8) = 640 - o by omega]
        exact (hcons _ hq).byte hi
    intro i hi
    have hi : i < 13 := hi
    by_cases h1 : i < 8
    · refine (congrArg (fun j ↦ m'.dmem.get? (sa mi 632 + BitVec.ofNat 64 j)) (show i = 8 - 8 + i by omega)).trans
        ((key (o := 8) (n := 8) (v := 7021803615734293551) (by simp [consts]) (by decide) (by decide) i h1).trans (path_bytes.1 i h1))
    by_cases h2 : i < 12
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp h1)
      refine (key (o := 16) (n := 4) (v := 1836016750) (by simp [consts]) (by decide) (by decide) j (by omega)).trans
        (path_bytes.2.1 j (by omega))
    · obtain rfl : i = 12 := by omega
      exact (key (o := 20) (n := 1) (v := 0) (by simp [consts]) (by decide) (by decide) 0 (by decide)).trans path_bytes.2.2

/-- The words the closure's end writes. -/
theorem err_written {S1 : SState} {ret : BitVec 64} {t : Sym} (hm : Match (env mi m ret) S1 m')
    (hw : S1.mem = [⟨3, 0, 4, .lit 2⟩, ⟨1, 24, 8, t⟩]) (ht : t.eval (env mi m ret) ≠ 0#64)
    (hf : PathMaskAt mi.dmem → OpenFailed V e) :
    ∃ w, WordAt m'.dmem (sa mi 136) 4 w ∧ (w = 0 ∧ WordAt m'.dmem (sa mi 24) 8 0 ∨
      ∃ v : BitVec 64, v ≠ 0#64 ∧ WordAt m'.dmem (sa mi 24) 8 v.toNat ∧ (PathMaskAt mi.dmem → OpenFailed V e)) := by
  have h2 := word_written hm (r := 3) (o := 0) (n := 4) (b := sa mi 136) (sz := 4) rfl (by decide) (v := .lit 2)
    (fun i hi ↦ by
      rw [hw]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      | _ + 4, h => omega) (by simp only [Sym.eval]; decide)
  have h3 := word_written hm (r := 1) (o := 24) (n := 8) (b := sa mi 48) (sz := 32) rfl (by decide) (v := t)
    (fun i hi ↦ by
      rw [hw]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      | _ + 8, h => omega) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show sa mi 136 + BitVec.ofNat 64 0 = sa mi 136 from BitVec.add_zero _] at h2
  rw [sa_add (by decide)] at h3
  exact ⟨_, h2, .inr ⟨_, ht, h3, hf⟩⟩

/-- **After `open_c`.** -/
theorem dev_back (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 45)) (hM : Mid rt S σ0 mi m1 σ st.data)
    (h : WordAt st.data.dmem (sa mi 224) 4 0 ∨ WordAt st.data.dmem (sa mi 224) 4 1 ∧ ∃ v : BitVec 64, v ≠ 0#64 ∧
      WordAt st.data.dmem (sa mi 216) 8 v.toNat ∧ (PathMaskAt mi.dmem → OpenFailed V e)) : Eventually (step1 Host.exe) (Goal N V e rt S σ0 mi m1) st := by
  have hB := he.base
  have tag : ∀ t : Nat, t < 2 ^ 32 → WordAt st.data.dmem (sa mi 224) 4 t →
      ∀ w ∈ [(⟨0, 416, 4, .lit t⟩ : Write)], ∀ i < w.n,
        st.data.dmem.get? ((env mi st.data (Host.addrOf (k + 0)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
          some (byteOf (w.v.eval (env mi st.data (Host.addrOf (k + 0)).toBitVec)) i) := fun t ht h w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    refine kword (b := 640) (len := 4) (x := BitVec.ofNat 64 t) rfl (by simp) rfl ?_ rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact h
  rcases h with h | ⟨h, v, hv, hvw, hf⟩
  · refine dwalk he hS hp hM (vs := []) (kn := [⟨0, 416, 4, .lit 0⟩]) w45a 0 [(1, 0, 32), (2, 0, 4), (3, 0, 4)] rfl rfl
      hpc (tag 0 (by decide) h) (fun _ h ↦ nomatch h) fun lf hlf st1 h1 hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    have hs2 := h1.1.sameOutside_within (env_wf he hS hM.run) (lim := [(2, 0, 4)]) rfl
    have hr : Run rt σ σ (InRange (la hrkDevice + 4#64) 4) st.data st1.data :=
      run_of he hS hM.run hk (fun p hp ↦ hs2 p fun ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ hp (by
        rw [List.mem_singleton] at hq
        subst hq
        cases hb
        rw [Sym.inRange_iff (dev_nat hB).1]
        simp only at h4 h5
        omega)) (fun _ hp ↦ .inr (.inr (.inl hp))) (he.base.os_same hs2 fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ os_dev4 he.base (by
        rw [List.mem_singleton] at hq
        subst hq
        cases hb
        rw [Sym.inRange_iff (dev_nat hB).1]
        simp only at h4 h5
        omega))
    have hno : ∀ {n i : Nat}, n ≤ 632 → i < n + 8 →
        ¬ InRange (la hrkDevice + 4#64) 4 (sa mi n + BitVec.ofNat 64 i) := fun hn hi hin ↦ by
      obtain ⟨j, hj, hp⟩ := inRange_off hin
      exact (hB.stat_ok ((dev_nat hB).2 j hj)).2.2 (hp ▸ (sa_byte hB (by omega) hi).2)
    have ha := all he hS hM.run
    exact end_ok he hS hM h1.1 hk hs rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨rfl, rfl⟩ h1.2.2
      ⟨0, sa_word hB ha hr (by omega) (by decide) hM.word fun i hi ↦ hno (by decide) (by omega),
        .inl ⟨rfl, sa_word hB ha hr (by omega) (by decide) hM.err0 fun i hi ↦ hno (by decide) (by omega)⟩⟩
  · refine dwalk he hS hp hM (vs := []) (kn := [⟨0, 416, 4, .lit 1⟩]) w45b 0 [(1, 0, 32), (2, 0, 4), (3, 0, 4)] rfl rfl
      hpc (tag 1 (by decide) h) (fun _ h ↦ nomatch h) fun lf hlf st1 h1 hk hs ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    refine end_ok he hS hM h1.1 hk hs rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨rfl, rfl⟩ h1.2.2
      (err_written h1.1 rfl (fun h0 ↦ hv ?_) hf)
    have hl := load_eval (env := env mi st.data (Host.addrOf (k + 0)).toBitVec) (r := 0) (off := 424)
      (sa_add (n := 640) (by decide)) hvw
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hl
    exact hl.symm.trans h0

/-- **A walk that writes no memory** and keeps the body's registers. -/
theorem Mid.still (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hM : Mid rt S σ0 mi m1 σ m) {ret : BitVec 64} {S1 : SState}
    (hm : Match (env mi m ret) S1 m') (hw : S1.mem = [])
    (h : ∀ r ∈ [Reg64.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15], S1.reg r = (bodyS []).reg r) :
    Mid rt S σ0 mi m1 σ m' := by
  have hd : m'.dmem = m.dmem := hm.dmem_eq_ro (env_wf he hS hM.run) hw
  have g : ∀ {r : Reg64} {v : Sym}, r ∈ [Reg64.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15] → (bodyS []).reg r = some v →
      reg m' r = v.eval (env mi m ret) := fun hr hv ↦ hm.regs _ _ ((h _ hr).trans hv)
  refine hM.next he hS (run_of he hS hM.run (by rw [hd]; exact fun _ h ↦ h) (fun p _ ↦ by rw [hd])
    (fun _ hp ↦ hp.wd he.base hS) (.of_eq hd)) ⟨?_, ?_, ?_, ?_, ?_, hm.df.trans hM.regs.2.2.2.2.2⟩
    ⟨g (r := .r12) (by simp) rfl, g (r := .r13) (by simp) rfl⟩
  · exact (g (r := .rsp) (by simp) rfl).trans (sa_add (n := 640) (j := 8) (by decide))
  · exact (g (r := .rbp) (by simp) rfl).trans (sa_add (n := 640) (j := 456) (by decide))
  · exact (g (r := .rbx) (by simp) rfl).trans (BitVec.add_zero _)
  · exact (g (r := .r14) (by simp) rfl).trans (sa_add (n := 48) (j := 24) (by decide))
  · exact (g (r := .r15) (by simp) rfl).trans (BitVec.add_zero _)

/-- **The test of the path for a zero byte**, on vector registers: with the image's bytes of its constant, the word it
ends with has a sign in each byte, for every value of the stack's bytes behind the path. -/
theorem vec_ok (he : Pre rt S σ0 mi m1) (hS : 640 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 26)) (hM : Mid rt S σ0 mi m1 σ st.data)
    (hv0 : Two st.data .mm0 0 ones) (hv1 : Two st.data .mm1 0 0) (hv2 : Two st.data .mm2 ones ones)
    (hv3 : Two st.data .mm3 ones 0) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 35) ∧ Mid rt S σ0 mi m1 σ st'.data ∧
      (PathMaskAt mi.dmem → Two st'.data .mm0 signs signs)) st := by
  have hB := he.base
  refine (step_zx hp hpc).bind fun st1 ⟨hpc1, hr1, hd1, hf1, hg1, hz1⟩ ↦ ?_
  have hM1 := hM.same hr1 hd1 hf1
  have keep : ∀ {r a b}, .mm3 ≠ r → Two st.data r a b → Two st1.data r a b := fun hr h i hi ↦ by
    rw [hg1 _ hr]
    exact h i hi
  refine dwalk he hS hp hM1 (vs := [vlit .mm0 0 ones, vlit .mm1 0 0, vlit .mm2 ones ones, vlit .mm3 ffs ffs]) (kn := [])
    w27 0 [] rfl rfl hpc1 (fun _ h ↦ nomatch h) (fun q hq ↦ ?_) fun lf hlf st2 h2 _ _ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (keep (by decide) hv0).ok
    · exact (keep (by decide) hv1).ok
    · exact (keep (by decide) hv2).ok
    · exact (hz1 hv3).ok
  rw [List.mem_singleton] at hlf
  subst hlf
  have hM2 : Mid rt S σ0 mi m1 σ st2.data := hM1.still he hS h2.1 rfl (by decide +kernel)
  have t0 : Two st2.data .mm0 0 ones := .of h2.1 rfl
  have t2 : Two st2.data .mm2 ones ones := .of h2.1 rfl
  have t3 : Two st2.data .mm3 ffs ffs := .of h2.1 rfl
  -- The packed word.
  have fin : ∀ st3 : MachineState, st3.pc = Host.addrOf (k + 34) → Mid rt S σ0 mi m1 σ st3.data →
      (PathMaskAt mi.dmem → Two st3.data .mm0 tops tops) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 35) ∧ Mid rt S σ0 mi m1 σ st'.data ∧
        (PathMaskAt mi.dmem → Two st'.data .mm0 signs signs)) st3 := fun st3 hpc3 hM3 ht ↦
    (step_pack hp hpc3).bind fun st4 ⟨hpc4, hr4, hd4, hf4, hz4⟩ ↦
      .done _ ⟨hpc4, hM3.same hr4 hd4 hf4, fun h ↦ hz4 (ht h)⟩
  by_cases hpm : PathMaskAt mi.dmem
  · -- The comparison's word.
    have hX : ((Sym.load 0 16 8).eval (env mi st1.data (Host.addrOf (k + 0)).toBitVec)).toNat % 2 ^ 32 = 1836016750 := by
      have ha := all he hS hM1.run
      have hm : Mapped st1.data.dmem (sa mi 624) 8 := fun i hi ↦
        have hs := (sa_byte hB (n := 624) (i := i) (by omega) (by omega)).2
        ha.kept _ (stackOk_mapped hB.rt.1 hs) (hB.rt.2.2.2.1 _ hs)
      have hw := wordAt_self hm
      have hl : wordOf st1.data.dmem (sa mi 624) 8 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
      have hv : (Sym.load 0 16 8).eval (env mi st1.data (Host.addrOf (k + 0)).toBitVec) =
          BitVec.ofNat 64 (wordOf st1.data.dmem (sa mi 624) 8) :=
        load_eval (a := sa mi 624) (sa_add (mi := mi) (n := 640) (j := 16) (by decide)) hw
      rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
      exact low_word hw (hM1.cons (16, 4, 1836016750) (by simp [consts])) (by decide)
    obtain ⟨v, hv, hev⟩ := zeroW_mem hX
    have hv64 : v < 2 ^ 64 := (by decide +kernel : ∀ v ∈ masks, v < 2 ^ 64) v hv
    have hx1 := h2.1.vregs .mm1 [zeroW, .lit ones] (by decide +kernel)
    have hpm2 := hB.mask (all he hS hM2.run) (fun _ hp ↦ hp) hpm
    obtain ⟨lf, hw, hs, hme, hvr, hrg⟩ := maskOk_run (maskOk_all v hv)
    · refine dwalk he hS hp hM2 (vs := [vlit .mm0 0 ones, vlit .mm1 v ones, vlit .mm2 ones ones, vlit .mm3 ffs ffs])
        (kn := maskW) hw 0 [] (by simp [rets, hs]) (by rw [List.all_cons, writesWithin, hme]; rfl) h2.2.2 (fun w hw i hi ↦ ?_)
        (fun q hq ↦ ?_) fun lf' hlf st3 h3 _ _ ↦ ?_
      · simp only [maskW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact (hpm2 (0 + i) (by simp only at hi; show 0 + i < 16; omega)).trans (mask_bytes.1 i hi)
        · exact (hpm2 (8 + i) (by simp only at hi; show 8 + i < 16; omega)).trans (mask_bytes.2 i hi)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact t0.ok
        · intro j hj
          refine (hx1 j hj).trans ?_
          match j with
          | 0 => exact hev
          | 1 => rfl
          | _ + 2 => rfl
        · exact t2.ok
        · exact t3.ok
      · rw [List.mem_singleton] at hlf
        subst hlf
        obtain ⟨hm3, -, hpc3⟩ := h3
        rw [hs] at hpc3
        exact fin st3 hpc3 (hM2.still he hS hm3 hme fun r hr ↦ hrg r hr) fun _ ↦ .of hm3 hvr
  · refine dwalk he hS hp hM2 (vs := [vlit .mm0 0 ones, vatom .mm1, vlit .mm2 ones ones, vlit .mm3 ffs ffs]) (kn := [])
      w29 0 [] rfl rfl h2.2.2 (fun _ h ↦ nomatch h) (fun q hq ↦ ?_) fun lf hlf st3 h3 _ _ ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact t0.ok
      · exact vecOk_atom rfl
      · exact t2.ok
      · exact t3.ok
    · rw [List.mem_singleton] at hlf
      subst hlf
      exact fin st3 h3.2.2 (hM2.still he hS h3.1 rfl (by decide +kernel)) fun h ↦ absurd h hpm

/-- **The body**, from the first vector instruction. -/
theorem dev_body (he : Pre rt S σ0 mi m1) (hS : 640 + (80 + S0) ≤ S) (hp : NativeRustcX64.Placed code k)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {W : Seen} {A : Label → Int64 → Prop} (hA : A "open64" (Host.addrOf (ko + 95)))
    (hW : HrkCallsWith rt Cm U S0 e W) {Z : BitVec 64 → Prop} {E D : Nat → Seen → MachineState → Prop} (hX : Keeps rt Cm U I W A e Z E D) {F : Seen} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 26)) (hM : Mid rt S σ0 mi m1 σ st.data)
    (hv0 : Two st.data .mm0 0 ones) (hv1 : Two st.data .mm1 0 0) (hv2 : Two st.data .mm2 ones ones)
    (hv3 : Two st.data .mm3 ones 0) (hx : Z (rspOf mi - 640#64 - 80#64))
    {q : Nat} (K : ∀ q F', Seen.Le F F' → ∀ r, r.pc = retOf m1 ∧ rspOf r.data = rspOf m1 + 8#64 ∧ Post F' e rt S σ0 mi m1 r.data → Eventually (step1 Host.exe) (E q F') r) :
    Eventually (step1 Host.exe) (E q F) st := by
  have hS' : 640 ≤ S := by omega
  have hB := he.base
  have h1 := hB.rt.1.1
  -- The test of the path.
  refine (vec_ok he hS' hp hpc hM hv0 hv1 hv2 hv3).bind fun st3 ⟨hpc3, hM3, hv⟩ ↦ ?_
  refine dwalk he hS' hp hM3 (vs := [vatom .mm0]) (kn := []) w35 45 [(0, 0, 8), (1, 0, 32), (3, 0, 4)] rfl rfl hpc3
    (fun _ h ↦ nomatch h) (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      exact vecOk_atom rfl) fun lf hlf st4 h4 hk4 hs4 ↦ ?_
  have hwf := env_wf (ret := (Host.addrOf (k + 45)).toBitVec) he hS' hM3.run
  have h74 : (Sym.label ".Lanon.d74135bdccc798679365a46b1d65ca28.74").eval
      (env mi st3.data (Host.addrOf (k + 45)).toBitVec) ≠ 0#64 := hB.img.2.2.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- A zero byte in the path: not with the image's constant.
    refine Eventually.bind (p := Goal (fun _ ↦ False) F e rt S σ0 mi m1) ?_ fun st' h ↦ h.elim (K q F .refl st') False.elim
    refine end_ok he hS' hM3 h4.1 hk4 (h4.1.sameOutside_within hwf rfl) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨rfl, rfl⟩
      h4.2.2 (err_written h4.1 rfl h74 fun hpm ↦ ?_)
    have hl := (hv hpm).ok (env := env mi st3.data (Host.addrOf (k + 45)).toBitVec)
    have h0 : (Sym.vreg .mm0 0).eval (env mi st3.data (Host.addrOf (k + 45)).toBitVec) = BitVec.ofNat 64 signs :=
      hl 0 (by decide)
    have h1 : (Sym.vreg .mm0 1).eval (env mi st3.data (Host.addrOf (k + 45)).toBitVec) = BitVec.ofNat 64 signs :=
      hl 1 (by decide)
    have hc := h4.2.1.1
    simp only [SBool.eval, Sym.eval] at hc h0 h1
    simp only [h0, h1] at hc
    exact absurd hc (by decide +kernel)
  · -- AL is `1` here.
    have h0 := of_decide_eq_true (zero8.symm.trans h4.2.1.1)
    rw [merge8] at h0
    exact absurd h0 (by decide)
  -- The call of `open_c`.
  have hs4' := h4.1.sameOutside_within hwf (lim := [(0, 0, 8)]) rfl
  have hr4 : Run rt σ σ (Wm S mi) st3.data st4.data := (run_of he hS' hM3.run (W := fun p ↦
      (rspOf mi).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat - 632) hk4
    (fun p hp ↦ hs4' p fun ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ hp (by
      rw [List.mem_singleton] at hq
      subst hq
      cases hb
      rw [sa_nat hB hS'] at h5 h6
      simp only at h5 h6
      omega)) (fun _ hp ↦ .inl ⟨hp.1, by omega⟩) (hB.os_same hs4' fun p ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ hB.os_scr (hB.scr (by
      rw [List.mem_singleton] at hq
      subst hq
      cases hb
      rw [sa_nat hB hS'] at h5 h6
      rw [scratch_iff hB.rt.1.1]
      simp only at h5 h6
      omega)))).mono fun _ hp ↦ .inl hp
  have a : ∀ {j : Nat}, j ≤ 640 → sa mi 640 + BitVec.ofNat 64 j = sa mi (640 - j) := fun h ↦ sa_add h
  have hrsp4 : reg st4.data .rsp = sa mi 640 := (h4.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hdi4 : reg st4.data .rdi = sa mi 224 := (h4.1.regs .rdi _ rfl).trans (a (j := 416) (by decide))
  have hdf4 : st4.data.df = false := h4.1.df.trans hM3.regs.2.2.2.2.2
  have ha3 := all he hS' hM3.run
  have hcons : ∀ q ∈ consts, WordAt st4.data.dmem (sa mi (640 - q.1)) q.2.1 q.2.2 := by
    have := (hM3.next he hS' (m' := { st4.data with regs := st3.data.regs, df := st3.data.df })
      (hr4.congr rfl) ?_ ?_).cons
    · exact this
    all_goals first
      | exact hM3.regs
      | exact ⟨rfl, rfl⟩
  have hpre : Open.Pre rt (80 + S0) σ st4.data := open_pre he hS hM3 hr4 hrsp4 hdi4
    ((h4.1.regs .rsi _ rfl).trans (a (j := 8) (by decide))) ((h4.1.regs .rdx _ rfl).trans (a (j := 392) (by decide)))
    hdf4 hcons
  refine Open.open_ok (Nat.le_refl _) hpo hpi hA hW hX (h4.2.2.1.trans (hpo.label (j := 0) rfl)) hpre
    (by rw [show rspOf st4.data = _ from hrsp4]; exact hx) fun q F' hle st5 h5 ↦ ?_
  obtain ⟨hpc5, hrsp5, ⟨σ', hr5⟩, hsv5, hdf5, hres⟩ := h5
  have hr5' : Run rt σ σ' (Wm S mi) st4.data st5.data := hr5.mono fun p hp ↦ by
    rcases hp with (hp | hp) | hp
    · left
      rw [scratch_iff (by rw [show rspOf st4.data = _ from hrsp4, sa_nat hB hS']; omega),
        show rspOf st4.data = _ from hrsp4, sa_nat hB hS'] at hp
      omega
    · exact .inr (.inr hp)
    · rw [hdi4] at hp
      exact .inr (.inl hp)
  have g4 := h4.1.regs
  have hM5 : Mid rt S σ0 mi m1 σ' st5.data := hM3.next he hS' (hr4.trans hr5')
    ⟨hrsp5.trans (by rw [show rspOf st4.data = _ from hrsp4]; exact a (j := 8) (by decide)),
      (hsv5 .rbp rfl).trans ((g4 .rbp _ rfl).trans (a (j := 456) (by decide))),
      (hsv5 .rbx rfl).trans ((g4 .rbx _ rfl).trans (BitVec.add_zero _)),
      (hsv5 .r14 rfl).trans ((g4 .r14 _ rfl).trans (sa_add (n := 48) (j := 24) (by decide))),
      (hsv5 .r15 rfl).trans ((g4 .r15 _ rfl).trans (BitVec.add_zero _)), hdf5⟩
    ⟨(hsv5 .r12 rfl).trans (g4 .r12 _ rfl), (hsv5 .r13 rfl).trans (g4 .r13 _ rfl)⟩
  rw [hdi4, sa_add (by decide)] at hres
  refine Eventually.bind (p := Goal (fun _ ↦ False) F' e rt S σ0 mi m1) ?_ fun st' h ↦ h.elim (K q F' hle st') False.elim
  exact dev_back he hS' hp (hpc5.trans h4.2.2.2) hM5 (hres.imp id fun ⟨h1, hf, v, hv, h2⟩ ↦
    ⟨h1, v, fun h0 ↦ absurd (h0 ▸ hv) (by decide), h2, fun _ ↦ hf⟩)

/-- **The closure.** -/
theorem dev_ok (hS : 640 + (80 + S0) ≤ S) (hp : NativeRustcX64.Placed code k)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {W : Seen} {A : Label → Int64 → Prop} (hA : A "open64" (Host.addrOf (ko + 95)))
    (hW : HrkCallsWith rt Cm U S0 e W) {Z : BitVec 64 → Prop} {E D : Nat → Seen → MachineState → Prop} (hX : Keeps rt Cm U I W A e Z E D) {F : Seen} {st : MachineState}
    (hpc : st.pc = Kraken.label! hrkDeviceClosure) (he : Pre rt S σ0 mi st.data) (hx : Z (rspOf mi - 640#64 - 80#64))
    {q : Nat} (K : ∀ q F', Seen.Le F F' → ∀ r, r.pc = retOf st.data ∧ rspOf r.data = rspOf st.data + 8#64 ∧ Post F' e rt S σ0 mi st.data r.data → Eventually (step1 Host.exe) (E q F') r) :
    Eventually (step1 Host.exe) (E q F) st := by
  have hS' : 640 ≤ S := by omega
  have hB := he.base
  have h1 := hB.rt.1.1
  have h2 := hB.rt.1.2.1
  have hpc' : st.pc = Host.addrOf (k + 0) := hpc.trans (hp.label (j := 0) rfl)
  have hrun0 : Run rt σ0 σ0 (Wd S mi) st.data st.data := Run.of_writes he.run.rtAt (fun _ h ↦ h) (fun _ _ ↦ rfl)
    (fun p hp ↦ he.run.not_own (hB.wr_map (hp.ok hB hS')) (hB.wr_own (hp.ok hB hS')))
    (fun p hp ↦ he.run.kept p (hB.wr_map (hp.ok hB hS')) (hB.wr_own (hp.ok hB hS'))) (fun l hl i hi h ↦ hB.wr_got l hl i hi (h.ok hB hS')) .refl
  have hwf : ∀ ret, (env mi st.data ret).WFRo := fun _ ↦ env_wf he hS' hrun0
  refine walk_run hp wEntry (hwf (Host.addrOf (k + 84)).toBitVec) (rets_ok (j := 84) rfl rfl) hpc'
    (cut_match (vs := []) (regs := [(.rsp, .ptr 0 464), (.rdi, .ptr 1 16), (.rsi, .ptr 3 0)])
      (kn := [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 1 24⟩, ⟨1, 16, 8, .ptr 1 0⟩])
      ⟨he.rsp.trans (sa_add (n := 640) (j := 464) (by decide)).symm,
        he.rdi.trans (sa_add (n := 48) (j := 16) (by decide)).symm, he.rsi.trans (BitVec.add_zero _).symm, trivial⟩
      (fun w hw ↦ ?_) fun _ h ↦ nomatch h) [(0, 0, 464), (1, 0, 8)] (fun lf hlf ↦ ?_) fun lf hlf st1 h hk hs ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact kword (b := 48) (len := 8) (x := la hrkDevice + 4#64) rfl (by decide) (BitVec.add_zero _) he.slot rfl
    · exact kword (b := 48) (len := 8) (x := sa mi 24) rfl (by decide) (sa_add (n := 48) (j := 24) (by decide))
        he.err rfl
    · exact kword (b := 48) (len := 8) (x := sa mi 48) rfl (by decide) (BitVec.add_zero _) he.cap rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The descriptor's place is not null.
    have h0 := and64.symm.trans (of_decide_eq_true (eq64.symm.trans h.2.1.1))
    have h0' : la hrkDevice + 4#64 = 0#64 := (BitVec.add_zero _).symm.trans h0
    have hn := (hB.st (la hrkDevice, 8) (by simp [hrkWrites, getrandomStatics, hrkDevice])).2.1
    unfold NoWrap at hn
    have h3 := congrArg BitVec.toNat h0'
    rw [toNat_add_of_lt (by simp only at hn; omega)] at h3
    exact absurd h3 (by simp)
  -- The writes.
  have hrun1 : Run rt σ0 σ0 (fun p ↦ ((rspOf mi).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat - 176) ∨
      ((rspOf mi).toNat - 48 ≤ p.toNat ∧ p.toNat < (rspOf mi).toNat - 40)) st.data st1.data := by
    refine run_of he hS' hrun0 hk (fun p hp ↦ hs p fun ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ hp ?_) (fun p hp ↦ ?_)
      (hB.os_same hs fun p ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ hB.os_scr (hB.scr ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h5 h6
      · rw [sa_nat hB hS'] at h5 h6
        exact .inl (by omega)
      · rw [sa_nat hB (by omega)] at h5 h6
        exact .inr (by omega)
    · refine hp.imp id fun hp ↦ .inl ?_
      rw [Sym.inRange_iff (by rw [sa_nat hB (by omega)]; omega), sa_nat hB (by omega)]
      omega
    · rw [scratch_iff h1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h5 h6
      · rw [sa_nat hB hS'] at h5 h6
        omega
      · rw [sa_nat hB (by omega)] at h5 h6
        omega
  have wr : ∀ (o n : Nat) (v : Sym) (x : Nat), o + n ≤ 472 →
      (∀ i < n, findWrite 0 (o + i) wEntry.S1.mem = some (v, i)) →
      (v.eval (env mi st.data (Host.addrOf (k + 84)).toBitVec)).toNat = x → x < 256 ^ n →
      WordAt st1.data.dmem (sa mi (640 - o)) n x := fun o n v x ho hw hv hx ↦ by
    have := word_written h.1 (r := 0) (o := o) (n := n) (b := sa mi 640) (sz := 472) rfl ho hw (by rw [hv]; exact hx)
    rwa [hv, sa_add (by omega)] at this
  have lt8 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ Nat.lt_of_lt_of_eq x.isLt (by decide)
  have o1 := wr 392 8 (.lit 1881195675648) 1881195675648 (by decide) (by decide +kernel) rfl (by decide)
  have o2 := wr 400 8 (.lit 1) 1 (by decide) (by decide +kernel) rfl (by decide)
  have hret : WordAt st1.data.dmem (sa mi (640 - 464)) 8 (retOf st.data).toBitVec.toNat := by
    have hrsp : rspOf st.data = sa mi 176 := he.rsp
    have hw : WordAt st.data.dmem (sa mi 176) 8 (retOf st.data).toBitVec.toNat := by
      rw [← hrsp]
      refine wordAt_ret fun i hi ↦ ?_
      rw [hrsp]
      exact he.run.kept _ (stackOk_mapped hB.rt.1 (sa_byte hB (by omega) (by omega)).2)
        (hB.rt.2.2.2.1 _ (sa_byte hB (by omega) (by omega)).2)
    refine sa_word hB he.run hrun1 (by omega) (by decide) hw fun i hi hx ↦ ?_
    rw [(sa_byte hB (n := 176) (i := i) (by omega) (by omega)).1] at hx
    omega
  refine dev_body he hS hp hpo hpi hA hW hX h.2.2 ⟨hrun1.mono fun p hp ↦ hp.imp id fun hp ↦ .inl (by
      rw [Sym.inRange_iff (by rw [sa_nat hB (by omega)]; omega), sa_nat hB (by omega)]
      omega), ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ?_, ?_, h.1.regs .r12 _ rfl, h.1.regs .r13 _ rfl⟩
    (.of h.1 rfl) (.of h.1 rfl) (.of h.1 rfl)
    (.of h.1 rfl) hx K
  · exact ⟨(h.1.regs .rsp _ rfl).trans (sa_add (n := 640) (j := 8) (by decide)),
      (h.1.regs .rbp _ rfl).trans (sa_add (n := 640) (j := 456) (by decide)),
      (h.1.regs .rbx _ rfl).trans (BitVec.add_zero _),
      (h.1.regs .r14 _ rfl).trans (sa_add (n := 48) (j := 24) (by decide)),
      (h.1.regs .r15 _ rfl).trans (BitVec.add_zero _), h.1.df.trans he.df⟩
  · simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact wr 432 8 (.reg .rbx) _ (by decide) (by decide +kernel) rfl (lt8 _)
    · exact wr 440 8 (.reg .r14) _ (by decide) (by decide +kernel) rfl (lt8 _)
    · exact wr 448 8 (.reg .r15) _ (by decide) (by decide +kernel) rfl (lt8 _)
    · exact wr 456 8 (.reg .rbp) _ (by decide) (by decide +kernel) rfl (lt8 _)
    · exact hret
  · have s1 : ∀ {o n v : Nat}, o + n ≤ 8 → v < 256 ^ n →
        (∀ i < n, 1881195675648 / 256 ^ (o + i) % 256 = v / 256 ^ i % 256) →
        WordAt st1.data.dmem (sa mi (640 - 392 - o)) n v := fun ho hv h ↦ by
      have := sub_word o1 ho hv h
      rwa [sa_add (by omega)] at this
    have s2 : ∀ {o n v : Nat}, o + n ≤ 8 → v < 256 ^ n → (∀ i < n, 1 / 256 ^ (o + i) % 256 = v / 256 ^ i % 256) →
        WordAt st1.data.dmem (sa mi (640 - 400 - o)) n v := fun ho hv h ↦ by
      have := sub_word o2 ho hv h
      rwa [sa_add (by omega)] at this
    simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wr 8 8 (.lit 7021803615734293551) _ (by decide) (by decide +kernel) rfl (by decide)
    · exact wr 16 4 (.lit 1836016750) _ (by decide) (by decide +kernel) rfl (by decide)
    · exact wr 20 1 (.lit 0) 0 (by decide) (by decide +kernel) rfl (by decide)
    · exact s1 (o := 0) (n := 4) (v := 0) (by decide) (by decide) (by decide)
    · exact s1 (o := 4) (n := 4) (v := 438) (by decide) (by decide) (by decide)
    · exact s2 (o := 0) (n := 1) (v := 1) (by decide) (by decide) (by decide)
    · exact s2 (o := 1) (n := 1) (v := 0) (by decide) (by decide) (by decide)
    · exact s2 (o := 2) (n := 1) (v := 0) (by decide) (by decide) (by decide)
    · exact s2 (o := 3) (n := 1) (v := 0) (by decide) (by decide) (by decide)
    · exact s2 (o := 4) (n := 1) (v := 0) (by decide) (by decide) (by decide)
    · exact s2 (o := 5) (n := 1) (v := 0) (by decide) (by decide) (by decide)
  · refine sa_word hB he.run hrun1 (by omega) (by decide) he.err0 fun i hi hx ↦ ?_
    rw [(sa_byte hB (n := 24) (i := i) (by omega) (by omega)).1] at hx
    omega
  · refine sa_word hB he.run hrun1 (by omega) (by decide) he.word fun i hi hx ↦ ?_
    rw [(sa_byte hB (n := 136) (i := i) (by omega) (by omega)).1] at hx
    omega

end

end

end Dev

end ProverAsm.Runtime.Hrk
