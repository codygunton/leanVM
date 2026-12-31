module

public import ProverAsm.Runtime.X64.Hrk.Steps
public import ProverAsm.Runtime.X64.Topology.External
import all ProverAsm.Runtime.X64.Hrk.CalleeWalks

/-!
# `File::open_c` for any path (x86-64)

`Hrk/Open.lean` has the function for `getrandom::DEVICE`, whose path is `/dev/urandom`. Here the path is any string of the caller's.

`Pre`: the entry, with the options the closure passes (read only, mode `438`), the path a string of the caller's and
the result's place. `Post`: the return, the result a descriptor (tag `0`) or an operating system's code (tag `1`).
`open_gen`: the function gets there from the contracts of `open64` and `__errno_location` (`Calls`); an interrupted
`open64` is called again. What `open64` says of a descriptor, `K`, is said of the one in the result; `open_ok` is the
case of `IoLibc`, which says nothing.
-/

namespace ProverAsm.Runtime.Topo.OpenAny

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FileOpenC (code jumpTargets)
open ProverAsm.Runtime.Hrk.Open

@[expose] public section

/-- The frame: 80 bytes below the entry's RSP. -/
abbrev fo (m0 : MachineData) : BitVec 64 := rspOf m0 - 80#64

/-- The options' fields: offset, bytes, value. -/
def optWords : List (Nat × Nat × Nat) :=
  [(0, 4, 0), (4, 4, 438), (8, 1, 1), (9, 1, 0), (10, 1, 0), (11, 1, 0), (12, 1, 0), (13, 1, 0)]

/-- Bytes the code neither owns nor writes on its stack or in the statics. -/
def Off [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (a + BitVec.ofNat 64 i) ∧ ¬ Stat (a + BitVec.ofNat 64 i)

/-- **The entry**: RDI the result's 16 bytes, RSI the path, RDX the options. -/
structure Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  base : Base rt S σ0 m0
  res : Off S σ0 m0 (reg m0 .rdi) 16
  resGot : GotApart (reg m0 .rdi) 16
  resReads : ∀ r ∈ hrkReads, Apart (reg m0 .rdi) 16 r.1 r.2
  opt : Off S σ0 m0 (reg m0 .rdx) 16
  resOpt : Apart (reg m0 .rdi) 16 (reg m0 .rdx) 16
  opts : ∀ q ∈ optWords, WordAt m0.dmem (reg m0 .rdx + BitVec.ofNat 64 q.1) q.2.1 q.2.2
  path : ∃ n, Off S σ0 m0 (reg m0 .rsi) (n + 1) ∧ m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 n) = some 0

/-- The writes before the result's: the stack and `OS_FUNCTIONS`. -/
def Wo [Kraken.Labels] (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 S p ∨ InRange (la hrkOsFunctions) 8 p

/-- The function's writes. -/
def Wp [Kraken.Labels] (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := Wo S m0 p ∨ InRange (reg m0 .rdi) 16 p

/-- **The return.** -/
def Post [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 m : MachineData) : Prop :=
  (∃ σ, Run rt σ0 σ (Wp S m0) m0 m) ∧ (∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) ∧
    m.df = false ∧ (WordAt m.dmem (reg m0 .rdi) 4 0 ∨
      WordAt m.dmem (reg m0 .rdi) 4 1 ∧ ∃ v : BitVec 64, v.toNat % 4 = 2 ∧
        WordAt m.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 8 v.toNat)

/-- **What the function takes of the C library**, for a path that meets `P`: `open64` as in `IoLibc`, which gives a
descriptor with `K`, a statement on the runtime's bytes; and `__errno_location`. -/
structure Calls [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) (P : DataMem → BitVec 64 → Prop)
    (K : RtState → DataMem → BitVec 32 → Prop) : Prop where
  errno : ErrnoLocationSpec rt S e
  open64 : ∀ σ, Spec (Kraken.label! "open64")
    (fun m ↦ CallPre rt S σ m ∧ (∃ n, CallerBytes σ S m (reg m .rdi) (n + 1) ∧
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 n) = some 0) ∧ P m.dmem (reg m .rdi))
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧
      ((reg m' .rax).setWidth 32 = -1#32 ∧ Interrupted m'.dmem e → ∀ n, R.Left σ m.dmem n → ∃ n' < n,
        R.Left σ' m'.dmem n') ∧
      ((reg m' .rax).setWidth 32 ≠ -1#32 → K σ' m'.dmem ((reg m' .rax).setWidth 32))) ∧ m'.df = false)
  frame : ∀ σ d d' fd, K σ d fd → (∀ p, σ.own p → d'.get? p = d.get? p) → K σ d' fd

/-- **The return**, with the descriptor `fd` in the result and what `open64` says of it. -/
def PostK [Kraken.Labels] (K : RtState → DataMem → BitVec 32 → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (m0 m : MachineData) : Prop :=
  ∃ σ, Run rt σ0 σ (Wp S m0) m0 m ∧ (∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) ∧
    m.df = false ∧ ((WordAt m.dmem (reg m0 .rdi) 4 0 ∧ ∃ fd : BitVec 32,
        WordAt m.dmem (reg m0 .rdi + BitVec.ofNat 64 4) 4 fd.toNat ∧ K σ m.dmem fd) ∨
      WordAt m.dmem (reg m0 .rdi) 4 1 ∧ ∃ v : BitVec 64, v.toNat % 4 = 2 ∧
        WordAt m.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 8 v.toNat)

/-- The stack below the function's locals and its callees'. -/
def Lo (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 72

/-- The words of the frame, by their place. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m0 .rsi), (24, reg m0 .rdi), (32, reg m0 .rbx), (40, reg m0 .r12), (48, reg m0 .r13), (56, reg m0 .r14),
    (64, reg m0 .r15), (72, reg m0 .rbp), (80, (retOf m0).toBitVec)]

/-- The loop's registers, RSP at `sp`. -/
def Regs [Kraken.Labels] (m0 : MachineData) (sp : BitVec 64) (m : MachineData) : Prop :=
  reg m .rsp = sp ∧ reg m .rbp = fo m0 + 72#64 ∧ reg m .rbx = la "open64" ∧ reg m .r12 = 438#64 ∧
    reg m .r14 = la hrkOsTable ∧ reg m .r15 = 524288#64 ∧ m.df = false

/-- **A state of the loop**, the runtime at `σ`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (m : MachineData) : Prop where
  run : Run rt σ0 σ (Wo S m0) m0 m
  regs : Regs m0 (fo m0 + 8#64) m
  saved : ∀ q ∈ saves m0, WordAt m.dmem (fo m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- The regions the walks write. -/
def wr [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(fo m0, 88), (reg m0 .rdi, 16), (la hrkOsFunctions, 8)]

/-- The regions they only read. -/
def rd [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdx, 16), (gotAddr "open64", 8), (gotAddr "__errno_location", 8), (la hrkOsTable, 24)]

/-- The environment of a walk from `m`, `ex` the thread's `errno` where the walk reads it. -/
def env [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) (ex : Option (BitVec 64)) : Env :=
  { Env.ofMachine m (wr m0 ++ (rd m0 ++ ex.toList.map (·, 4))) (fun _ ↦ 0) ret with
    roRegions := List.range' 3 (4 + ex.toList.length) }

/-- The registers the return pops, by their place in the frame. -/
def pops : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {m0 m m1 : MachineData} {ret : BitVec 64}
  {ex : Option (BitVec 64)}

theorem Wo.wr (he : Base rt S σ0 m0) {p : BitVec 64} (h : Wo S m0 p) : scratchRet m0 S p ∨ Stat p :=
  h.imp he.scr fun h ↦ ⟨(la hrkOsFunctions, 8), by simp [hrkWrites], h⟩

theorem frame_nat (he : Base rt S σ0 m0) (hS : 80 ≤ S) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ (fo m0).toNat = (rspOf m0).toNat - 80 := by
  have h1 := he.rt.1.1
  exact ⟨h1, he.rt.1.2.1, toNat_sub_of_le (by omega)⟩

/-- A byte of the frame or of the return address is on the stack. -/
theorem frame_scr (he : Base rt S σ0 m0) (hS : 80 ≤ S) {i : Nat} (hi : i < 88) :
    scratchRet m0 S (fo m0 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ := frame_nat he hS
  rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
  omega

theorem Lo.wo (he : Base rt S σ0 m0) {p : BitVec 64} (h : Lo S m0 p) : Wo S m0 p := .inl (by
  have h1 := he.rt.1.1
  rw [scratch_iff h1]
  unfold Lo at h
  omega)

/-- The regions the walks only read. -/
theorem rd_ok (he : Pre rt S σ0 m0) {r : BitVec 64 × Nat} (hr : r ∈ rd m0) :
    Off S σ0 m0 r.1 r.2 ∧ 0 < r.2 ∧ Apart (reg m0 .rdi) 16 r.1 r.2 := by
  have key : r ∈ hrkReads → Mapped m0.dmem r.1 r.2 → 0 < r.2 →
      Off S σ0 m0 r.1 r.2 ∧ 0 < r.2 ∧ Apart (reg m0 .rdi) 16 r.1 r.2 := fun hr hm h0 ↦
    ⟨⟨hm, (he.base.reg r (List.mem_append_right _ hr)).1, fun i hi ↦ he.base.read_ok hr hi⟩, h0, he.resReads r hr⟩
  simp only [rd, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨he.opt, by simp, he.resOpt⟩
  · exact key (by simp [hrkReads, hrkImageReads]) he.base.img.2.2.1.1 (by simp)
  · exact key (by simp [hrkReads, hrkLibcSyms]) (he.base.slots _ (by simp [hrkLibcSyms])).1 (by simp)
  · exact key (by simp [hrkReads]) he.base.img.2.2.2.2.2.2.1 (by simp)

/-- The regions the walks write. -/
theorem wr_ok (he : Pre rt S σ0 m0) (hS : 80 ≤ S) {r : BitVec 64 × Nat} (hr : r ∈ wr m0) :
    NoWrap r.1 r.2 ∧ Mapped m0.dmem r.1 r.2 ∧ 0 < r.2 ∧ ∀ i < r.2, ¬ σ0.own (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ := frame_nat he.base hS
  simp only [wr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨by unfold NoWrap; simp only; omega, fun i hi ↦ stackOk_mapped he.base.rt.1 (frame_scr he.base hS hi),
      by simp, fun i hi ↦ he.base.rt.2.2.2.1 _ (frame_scr he.base hS hi)⟩
  · exact ⟨he.res.2.1, he.res.1, by simp, fun i hi ↦ (he.res.2.2 i hi).1⟩
  · obtain ⟨h4, h5, h6⟩ := he.base.st (la hrkOsFunctions, 8) (by simp [hrkWrites])
    exact ⟨h5, h4, by simp, fun i hi ↦ (h6 i hi).2⟩

theorem os_stat (he : Pre rt S σ0 m0) {i : Nat} (hi : i < 8) : Stat (la hrkOsFunctions + BitVec.ofNat 64 i) :=
  ⟨(la hrkOsFunctions, 8), by simp [hrkWrites],
    inRange_at (he.base.st (la hrkOsFunctions, 8) (by simp [hrkWrites])).2.1 hi⟩

/-- Bytes off the stack and the statics are not written before the result is. -/
theorem Off.not_wo (he : Base rt S σ0 m0) {a : BitVec 64} {n i : Nat} (h : Off S σ0 m0 a n) (hi : i < n) :
    ¬ Wo S m0 (a + BitVec.ofNat 64 i) := fun hw ↦ (hw.wr he).elim (h.2.2 i hi).2.1 (h.2.2 i hi).2.2

/-- **A walk's environment is well formed.** -/
theorem env_wf (he : Pre rt S σ0 m0) (hS : 80 ≤ S) (hr : Run rt σ0 σ (Wo S m0) m0 m)
    (hex : ∀ a, ex = some a → ErrnoOwned σ m.dmem a) : (env m0 m ret ex).WFRo := by
  have hown : ∀ w ∈ wr m0, ∀ i < w.2, ¬ σ.own (w.1 + BitVec.ofNat 64 i) := fun w hw i hi ↦
    let h := wr_ok he hS hw
    hr.not_own (h.2.1 i hi) (h.2.2.2 i hi)
  have hfr : ∀ q : BitVec 64 × Nat, 0 < q.2 → NoWrap q.1 q.2 →
      (∀ i < q.2, ¬ scratchRet m0 S (q.1 + BitVec.ofNat 64 i)) → Apart (fo m0) 88 q.1 q.2 :=
    fun q h0 hn h ↦ apart_of_off (by decide) h0 (wr_ok he hS (r := (fo m0, 88)) (by simp [wr])).1 hn fun i hi hq ↦ by
      obtain ⟨j, hj, hp⟩ := inRange_off hq
      exact h j hj (hp ▸ frame_scr he.base hS hi)
  have hos := wr_ok he hS (r := (la hrkOsFunctions, 8)) (by simp [wr])
  have hosr : ∀ q : BitVec 64 × Nat, 0 < q.2 → Off S σ0 m0 q.1 q.2 → Apart (la hrkOsFunctions) 8 q.1 q.2 :=
    fun q h0 h ↦ apart_of_off (by decide) h0 hos.1 h.2.1 fun i hi hq ↦ by
      obtain ⟨j, hj, hp⟩ := inRange_off hq
      exact (h.2.2 j hj).2.2 (hp ▸ os_stat he hi)
  refine wfRo_split (wr m0) (rd m0 ++ ex.toList.map (·, 4)) rfl ?_ (fun r hm ↦ ?_) ?_ fun w hw r hm ↦ ?_
  · show List.range' 3 (4 + ex.toList.length) = _
    rw [List.length_append, List.length_map]
    rfl
  · rcases List.mem_append.mp hm with hm | hm
    · have h := wr_ok he hS hm
      exact ⟨fun i hi ↦ hr.kept _ (h.2.1 i hi) (h.2.2.2 i hi), h.1⟩
    · rcases List.mem_append.mp hm with hm | hm
      · have h := (rd_ok he hm).1
        exact ⟨fun i hi ↦ hr.kept _ (h.1 i hi) (h.2.2 i hi).1, h.2.1⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        have h := hex a (Option.mem_toList.mp ha)
        exact ⟨h.1, h.2.1⟩
  · have h1 := hfr (reg m0 .rdi, 16) (by simp) he.res.2.1 fun i hi ↦ (he.res.2.2 i hi).2.1
    have h2 := hfr (la hrkOsFunctions, 8) (by simp) hos.1 fun i hi ↦
      ((he.base.st (la hrkOsFunctions, 8) (by simp [hrkWrites])).2.2 i hi).1
    have h3 := (hosr (reg m0 .rdi, 16) (by simp) he.res).symm
    unfold wr
    refine .cons (fun q hq ↦ ?_) (.cons (fun q hq ↦ ?_) (.cons (fun q hq ↦ nomatch hq) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact h1
      · exact h2
    · rw [List.mem_singleton] at hq
      subst hq
      exact h3
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨h, h0, ha⟩ := rd_ok he hm
      simp only [wr, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact hfr r h0 h.2.1 fun i hi ↦ (h.2.2 i hi).2.1
      · exact ha
      · exact hosr r h0 h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      have h := hex a (Option.mem_toList.mp ha)
      have hw' := wr_ok he hS hw
      refine apart_of_off hw'.2.2.1 (by simp) hw'.1 h.2.1 fun i hi hin ↦ ?_
      obtain ⟨j, hj, hp⟩ := inRange_off hin
      exact hown w hw i hi (hp ▸ h.2.2 j hj)

/-- The words the walks read of the regions they do not write. -/
theorem words_ok (he : Pre rt S σ0 m0) (hr : Run rt σ0 σ (Wo S m0) m0 m) :
    ∀ w ∈ words, ∀ i < w.n, m.dmem.get? ((env m0 m ret ex).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (env m0 m ret ex)) i) := by
  have ho : ∀ q ∈ optWords, q.1 + q.2.1 ≤ 16 →
      WordAt m.dmem (reg m0 .rdx + BitVec.ofNat 64 q.1) q.2.1 q.2.2 := fun q hq hle ↦
    hr.word (he.opts q hq) (fun i hi ↦ by rw [addr_add]; exact (he.opt.2.2 _ (by omega)).1)
      fun i hi ↦ by rw [addr_add]; exact he.opt.not_wo he.base (by omega)
  have hw : ∀ p, Wo S m0 p → scratchRet m0 S p ∨ Stat p := fun p hp ↦ hp.wr he.base
  have hz : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have h1 : WordAt m.dmem (gotAddr "open64" + BitVec.ofNat 64 0) 8 (la "open64").toNat :=
    he.base.word hr hw (r := (gotAddr "open64", 8)) (by simp [hrkReads, hrkImageReads]) (by simp)
      (by rw [hz]; exact he.base.img.2.2.1)
  have h2 : WordAt m.dmem (gotAddr "__errno_location" + BitVec.ofNat 64 0) 8 (la "__errno_location").toNat :=
    he.base.word hr hw (r := (gotAddr "__errno_location", 8)) (by simp [hrkReads, hrkLibcSyms]) (by simp)
      (by rw [hz]; exact he.base.slots _ (by simp [hrkLibcSyms]))
  have h3 := he.base.word hr hw (r := (la hrkOsTable, 24)) (o := 16) (by simp [hrkReads]) (by simp) he.base.os
  intro w hw
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact WordAt.bytes (x := 0#64) (ho (0, 4, 0) (by simp [optWords]) (by simp))
  · exact WordAt.bytes (x := 438#64) (ho (4, 4, 438) (by simp [optWords]) (by simp))
  · exact WordAt.bytes (x := 1#64) (ho (8, 1, 1) (by simp [optWords]) (by simp))
  · exact WordAt.bytes (x := 0#64) (ho (9, 1, 0) (by simp [optWords]) (by simp))
  · exact WordAt.bytes (x := 0#64) (ho (10, 1, 0) (by simp [optWords]) (by simp))
  · exact WordAt.bytes (x := 0#64) (ho (11, 1, 0) (by simp [optWords]) (by simp))
  · exact WordAt.bytes (x := 0#64) (ho (12, 1, 0) (by simp [optWords]) (by simp))
  · exact WordAt.bytes (x := 0#64) (ho (13, 1, 0) (by simp [optWords]) (by simp))
  · exact h1.bytes
  · exact h2.bytes
  · exact h3.bytes

/-- **A walk's state holds.** -/
theorem cut_match (he : Pre rt S σ0 m0) (hr : Run rt σ0 σ (Wo S m0) m0 m) {regs : List (Reg64 × Sym)}
    {kn : List Write} (hregs : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (env m0 m ret ex)) regs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, m.dmem.get? ((env m0 m ret ex).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (env m0 m ret ex)) i)) :
    Match (env m0 m ret ex) (cut ex.toList.length regs kn) m :=
  { match_ofMachine_ro (m := m) (ro := List.range' 3 (4 + ex.toList.length))
      (sregions := [88, 16, 8, 16, 8, 8, 24] ++ List.replicate ex.toList.length 4)
      (regions := wr m0 ++ (rd m0 ++ ex.toList.map (·, 4))) (vars := fun _ ↦ 0) (ret := ret) (labels := labs)
      (by cases ex <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by trivial⟩) hregs ⟨rfl, rfl, rfl, rfl, trivial⟩ (bounds := []) trivial
      (aliases := []) trivial with
    known := fun w hw ↦ (List.mem_append.mp hw).elim (hk w) (words_ok he hr w) }

/-- The loop's registers, as the cuts have them. -/
theorem body_ok (h : Regs m0 (fo m0 + 8#64) m) :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (env m0 m ret ex)) body :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (BitVec.add_zero _).symm, h.2.2.2.2.2.1, trivial⟩

/-- The frame's word the loop reads. -/
theorem frame_ok (hM : Mid rt S σ0 m0 σ m) :
    ∀ w ∈ frame, ∀ i < w.n, m.dmem.get? ((env m0 m ret ex).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (env m0 m ret ex)) i) := by
  intro w hw
  rw [frame, List.mem_singleton] at hw
  subst hw
  have h := hM.saved (24, reg m0 .rdi) (by simp [saves])
  have hv : (Sym.ptr 1 0).eval (env m0 m ret ex) = reg m0 .rdi := BitVec.add_zero _
  have h' : WordAt m.dmem (fo m0 + BitVec.ofNat 64 24) 8 ((Sym.ptr 1 0).eval (env m0 m ret ex)).toNat := by
    rw [hv]
    exact h
  exact h'.bytes

/-- **A stretch of the loop**: its writes below the locals or in `OS_FUNCTIONS`. -/
theorem Mid.next (he : Pre rt S σ0 m0) (hS : 80 ≤ S) (hM : Mid rt S σ0 m0 σ m) {W : BitVec 64 → Prop}
    (hr : Run rt σ σ' W m m1) (hW : ∀ p, W p → Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p)
    (hregs : Regs m0 (fo m0 + 8#64) m1) : Mid rt S σ0 m0 σ' m1 := by
  obtain ⟨h1, h2, h3⟩ := frame_nat he.base hS
  refine ⟨hM.run.trans (hr.mono fun p hp ↦ (hW p hp).elim (Lo.wo he.base) .inr), hregs, fun q hq ↦ ?_⟩
  have hq1 : 16 ≤ q.1 ∧ q.1 ≤ 80 := by
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hsc : ∀ i < 8, scratchRet m0 S (fo m0 + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact frame_scr he.base hS (by omega)
  refine hr.word (hM.saved q hq) (fun i hi ↦ ?_) fun i hi hl ↦ ?_
  · exact hM.run.not_own (stackOk_mapped he.base.rt.1 (hsc i hi)) (he.base.rt.2.2.2.1 _ (hsc i hi))
  · rcases hW _ hl with hl | hl
    · unfold Lo at hl
      rw [addr_add, toNat_add_of_lt (by omega)] at hl
      omega
    · obtain ⟨j, hj, hp⟩ := inRange_off hl
      exact (he.base.stat_ok (os_stat he hj)).2.2 (hp ▸ hsc i hi)

/-- The writes of a walk of the loop: its locals and `OS_FUNCTIONS`. -/
theorem lim_ok (he : Pre rt S σ0 m0) (hS : 80 ≤ S) {p : BitVec 64}
    (h : InLim (env m0 m ret ex) [(0, 0, 8), (2, 0, 8)] p) : Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p := by
  obtain ⟨h1, h2, h3⟩ := frame_nat he.base hS
  obtain ⟨q, hq, b, sz, hb, h4, h5⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · cases hb
    refine .inl ?_
    unfold Lo
    simp only at h4 h5
    omega
  · cases hb
    refine .inr ?_
    rw [Sym.inRange_iff (wr_ok he hS (r := (la hrkOsFunctions, 8)) (by simp [wr])).1]
    simp only at h4 h5 ⊢
    omega

/-- A walk that writes the loop's locals only leaves `OS_FUNCTIONS` as it was. -/
theorem os_loc (he : Pre rt S σ0 m0) (hS : 80 ≤ S) (hs : SameOutside m.dmem m1.dmem (InLim (env m0 m ret ex) [(0, 0, 8)])) :
    OsStep m.dmem m1.dmem := he.base.os_same hs fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ he.base.os_scr (he.base.scr (by
  obtain ⟨h1, h2, h3⟩ := frame_nat he.base hS
  rw [List.mem_singleton] at hq
  subst hq
  cases hb
  rw [scratch_iff h1]
  simp only at h4 h5
  omega))

/-- **A walk of the loop is a `Run`**, and quiet. -/
theorem walk_run' (he : Pre rt S σ0 m0) (hS : 80 ≤ S) (hM : Mid rt S σ0 m0 σ m) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (InLim (env m0 m ret ex) [(0, 0, 8), (2, 0, 8)])) (ho : OsStep m.dmem m1.dmem) :
    Run rt σ σ (fun p ↦ Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p) m m1 ∧ Quiet σ m m1 := by
  have hW : ∀ p, Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p → scratchRet m0 S p ∨ Stat p := fun p hp ↦
    Wo.wr he.base (hp.elim (Lo.wo he.base) .inr)
  have hs' := fun p (hp : ¬ (Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p)) ↦ hs p fun h ↦ hp (lim_ok he hS h)
  have hown : ∀ p, Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p → ¬ σ.own p := fun p hp ↦
    hM.run.not_own (he.base.wr_map (hW p hp)) (he.base.wr_own (hW p hp))
  exact ⟨Run.of_writes hM.run.rtAt hk hs' hown (fun p hp ↦ hM.run.kept p (he.base.wr_map (hW p hp)) (he.base.wr_own (hW p hp)))
    (fun l hl i hi h ↦ he.base.wr_got l hl i hi (hW _ h)) ho, Quiet.of_same hs' hown⟩

end

section
variable [Host] {rt : Runtime} {R : Retries rt} {S S0 : Nat} {σ0 σ σ' : RtState} {m0 m m1 : MachineData}
  {e : BitVec 64} {k ki : Nat}

/-- What the function's run reaches. -/
@[expose] def Goal (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post rt S σ0 m0 st.data

/-- The same, with what `open64` says of a descriptor. -/
@[expose] def GoalK (K : RtState → DataMem → BitVec 32 → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ PostK K rt S σ0 m0 st.data

variable {P : DataMem → BitVec 64 → Prop} {K : RtState → DataMem → BitVec 32 → Prop}

/-- **A walk of the loop.** -/
theorem owalk (he : Pre rt S σ0 m0) (hS : 80 ≤ S) (hp : NativeRustcX64.Placed code k) {st : MachineState}
    (hr : Run rt σ0 σ (Wo S m0) m0 st.data) (ex : Option (BitVec 64))
    (hex : ∀ a, ex = some a → ErrnoOwned σ st.data.dmem a) {cuts : List Nat} {i : Nat} {regs : List (Reg64 × Sym)}
    {kn : List Write} {lv : List Leaf} (hw : run code jumpTargets cuts i (cut ex.toList.length regs kn) = some lv)
    (j : Nat) (lim : List (Nat × Nat × Nat)) (hret : rets j lv = true)
    (hlim : lv.all (fun lf ↦ writesWithin lf.S lim) = true) (hpc : st.pc = Host.addrOf (k + i))
    (hregs : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (env m0 st.data (Host.addrOf (k + j)).toBitVec ex)) regs)
    (hk : ∀ w ∈ kn, ∀ i < w.n,
      st.data.dmem.get? ((env m0 st.data (Host.addrOf (k + j)).toBitVec ex).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (env m0 st.data (Host.addrOf (k + j)).toBitVec ex)) i))
    {Q : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (env m0 st.data (Host.addrOf (k + j)).toBitVec ex) k st' →
      Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (env m0 st.data (Host.addrOf (k + j)).toBitVec ex) lim) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st :=
  walk_run hp hw (env_wf he hS hr hex) (rets_ok hret rfl) hpc (cut_match he hr hregs hk) lim
    (fun lf hlf ↦ List.all_eq_true.mp hlim lf hlf) cont

/-- The callee's precondition at a call of the loop. -/
theorem call_base (he : Pre rt S σ0 m0) (hS : 80 + S0 ≤ S) (hM : Mid rt S σ0 m0 σ m)
    (hr : Run rt σ σ (fun p ↦ Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p) m m1) (hrsp : rspOf m1 = fo m0)
    (hdf : m1.df = false) : Base rt S0 σ m1 :=
  he.base.step (hM.run.trans (hr.mono fun p hp ↦ hp.elim (Lo.wo he.base) .inr)) (fun p hp ↦ hp.wr he.base)
    (j := 80) hrsp hS (by decide) hdf

/-- The callee's scratch stack is below the locals. -/
theorem call_scr (he : Pre rt S σ0 m0) (hS : 80 + S0 ≤ S) (hrsp : rspOf m1 = fo m0) {p : BitVec 64}
    (h : scratch m1 S0 p) : Lo S m0 p := by
  obtain ⟨h1, h2, h3⟩ := frame_nat he.base (Nat.le_trans (Nat.le_add_right 80 S0) hS)
  rw [scratch_iff (by rw [hrsp, h3]; omega), hrsp, h3] at h
  unfold Lo
  omega

/-- The callee's return: the loop's registers again. -/
theorem Regs.back {sp : BitVec 64} {m2 : MachineData} (h : Regs m0 (fo m0) m1) (hs : Regs6 m1 m2)
    (hrsp : rspOf m2 = rspOf m1 + 8#64) (hdf : m2.df = false) (hsp : sp = fo m0 + 8#64) : Regs m0 sp m2 :=
  ⟨hrsp.trans (by rw [hsp, show rspOf m1 = _ from h.1]), (hs .rbp rfl).trans h.2.1, (hs .rbx rfl).trans h.2.2.1,
    (hs .r12 rfl).trans h.2.2.2.1, (hs .r14 rfl).trans h.2.2.2.2.1, (hs .r15 rfl).trans h.2.2.2.2.2.1, hdf⟩

omit [Host] in
/-- Where the return finds each callee-saved register. -/
theorem pops_saves : ∀ q ∈ pops, (q.2, reg m0 q.1) ∈ saves m0 := fun q hq ↦ by
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [saves]

omit [Host] in
theorem pops_all {r : Reg64} (h : calleeSaved r = true) : ∃ o, (r, o) ∈ pops := by
  cases r <;> simp_all [calleeSaved, pops]

omit [Host] in
theorem fo_ret : fo m0 + BitVec.ofInt 64 88 = rspOf m0 + 8#64 := by
  show rspOf m0 - 80#64 + 88#64 = _
  generalize rspOf m0 = r
  bv_omega

/-- **The return**, from a leaf that wrote the result `h` says. -/
theorem ret_ok (he : Pre rt S σ0 m0) (hM : Mid rt S σ0 m0 σ m) {S1 : SState} {st : MachineState}
    {ret : BitVec 64} (hm : Match (env m0 m ret none) S1 st.data) (hk : Kept m.dmem st.data.dmem)
    (hs : SameOutside m.dmem st.data.dmem (InLim (env m0 m ret none) [(1, 0, 16)]))
    (hrsp : S1.reg .rsp = some (.ptr 0 88))
    (hpops : AllOf (fun q ↦ S1.reg q.1 = some (.load 0 q.2 8)) pops)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval (env m0 m ret none)))
    (h : (WordAt st.data.dmem (reg m0 .rdi) 4 0 ∧ ∃ fd : BitVec 32,
        WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 4) 4 fd.toNat ∧ K σ st.data.dmem fd) ∨
      WordAt st.data.dmem (reg m0 .rdi) 4 1 ∧
      ∃ v : BitVec 64, v.toNat % 4 = 2 ∧ WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 8 v.toNat) :
    Eventually (step1 Host.exe) (GoalK K rt S σ0 m0) st := by
  have ld : ∀ {o : Nat} {x : BitVec 64}, (o, x) ∈ saves m0 → (Sym.load 0 o 8).eval (env m0 m ret none) = x :=
    fun {o x} h ↦ load_reg (a := fo m0 + BitVec.ofNat 64 o) rfl (hM.saved (o, x) h)
  have pop := popped hm hpops (f := fun r ↦ m0.regs.get64 r) fun q hq ↦ ld (pops_saves q hq)
  have hs' : SameOutside m.dmem st.data.dmem (InRange (reg m0 .rdi) 16) := fun p hp ↦
    hs p fun ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ hp (by
      rw [List.mem_singleton] at hq
      subst hq
      cases hb
      rw [Sym.inRange_iff he.res.2.1]
      simp only at h4 h5
      omega)
  have hoff : ∀ p, InRange (reg m0 .rdi) 16 p → ∃ i < 16, p = reg m0 .rdi + BitVec.ofNat 64 i :=
    fun p hp ↦ inRange_off hp
  have hr : Run rt σ σ (InRange (reg m0 .rdi) 16) m st.data := Run.of_writes hM.run.rtAt hk hs'
    (fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := hoff p hp
      exact hM.run.not_own (he.res.1 i hi) (he.res.2.2 i hi).1)
    (fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := hoff p hp
      exact hM.run.kept _ (he.res.1 i hi) (he.res.2.2 i hi).1) he.resGot (he.base.os_same hs' fun p hp ho ↦ by
      obtain ⟨i, hi, rfl⟩ := hoff p hp
      exact (he.res.2.2 i hi).2.2 (os_byte ho))
  refine .done _ ⟨?_, ?_, σ, (hM.run.mono fun p hp ↦ .inl hp).trans (hr.mono fun p hp ↦ .inr hp), fun r hr ↦ ?_,
    hm.df.trans hM.regs.2.2.2.2.2.2, h⟩
  · rw [hpc, ld (o := 80) (x := (retOf m0).toBitVec) (by simp [saves])]
    exact Int64.ofBitVec_toBitVec _
  · have h : st.data.regs.get64 .rsp = _ := hm.regs .rsp _ hrsp
    simp only [Sym.eval] at h
    exact h.trans fo_ret
  · obtain ⟨o, ho⟩ := pops_all hr
    exact pop (_, o) ho

/-- The path at the call of `open64`. -/
theorem path_ok (he : Pre rt S σ0 m0) (hS : 80 + S0 ≤ S) (hr : Run rt σ0 σ (Wo S m0) m0 m1)
    (hrsp : rspOf m1 = fo m0) : ∃ n, CallerBytes σ S0 m1 (reg m0 .rsi) (n + 1) ∧
      m1.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 n) = some 0 := by
  obtain ⟨n, h, h0⟩ := he.path
  refine ⟨n, ⟨fun i hi ↦ hr.kept _ (h.1 i hi) (h.2.2 i hi).1, h.2.1, fun i hi ↦
    ⟨hr.not_own (h.1 i hi) (h.2.2 i hi).1, fun hs ↦ (h.2.2 i hi).2.1 ?_⟩⟩, ?_⟩
  · exact scratchRet_down he.base.rt.1 (j := 80) hrsp hS hs
  · rw [hr.get_eq (h.1 n (by omega)) (h.2.2 n (by omega)).1 (h.not_wo he.base (by omega))]
    exact h0

/-- **After a failed `open64`**: an interrupted call goes back to the loop's head, any other error is the result. -/
theorem open_err (he : Pre rt S σ0 m0) (hS : 80 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 102)) (hM : Mid rt S σ0 m0 σ st.data) {x : BitVec 64}
    (hx : reg st.data .r13 = ((x.setWidth 32).signExtend 64).setWidth 64)
    (hos : WordAt st.data.dmem (la hrkOsFunctions) 8 (la hrkOsTable).toNat)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 89) → Mid rt S σ0 m0 σ st'.data → Quiet σ st.data st'.data →
      x.setWidth 32 = 4#32 → Eventually (step1 Host.exe) (GoalK K rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (GoalK K rt S σ0 m0) st := by
  have hS' : 80 ≤ S := Nat.le_trans (Nat.le_add_right 80 S0) hS
  refine owalk he hS' hp hM.run none (fun _ h ↦ nomatch h) w102 106 [(0, 0, 8), (2, 0, 8)] rfl rfl hpc
    (body_ok hM.regs) (fun w hw ↦ ?_) fun lf hlf st1 h hk hs ↦ ?_
  · rcases List.mem_cons.mp hw with rfl | hw
    · have hos' : WordAt st.data.dmem (la hrkOsFunctions + BitVec.ofNat 64 0) 8
          ((Sym.ptr 6 0).eval (env m0 st.data (Host.addrOf (k + 106)).toBitVec none)).toNat := by
        rw [show (Sym.ptr 6 0).eval (env m0 st.data (Host.addrOf (k + 106)).toBitVec none) = la hrkOsTable from
          BitVec.add_zero _, show la hrkOsFunctions + BitVec.ofNat 64 0 = la hrkOsFunctions from BitVec.add_zero _]
        exact hos
      exact hos'.bytes
    · exact frame_ok hM w hw
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hr1, hq1⟩ := walk_run' he hS' hM hk hs (os_loc he hS' (h.1.sameOutside_within (env_wf he hS' hM.run fun _ h ↦ nomatch h) rfl))
  have hrsp1 : rspOf st1.data = fo m0 := (h.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hg1 : Regs m0 (fo m0) st1.data := ⟨hrsp1, h.1.regs .rbp _ rfl, h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl,
    (h.1.regs .r14 _ rfl).trans (BitVec.add_zero _), h.1.regs .r15 _ rfl, h.1.df.trans hM.regs.2.2.2.2.2.2⟩
  have hb1 := call_base he hS hM hr1 hrsp1 hg1.2.2.2.2.2.2
  have hdi : reg st1.data .rdi = ((reg st.data .r13).setWidth 32).setWidth 64 := h.1.regs .rdi _ rfl
  have h131 : reg st1.data .r13 = reg st.data .r13 := h.1.regs .r13 _ rfl
  refine intr_ok hi h.2.2.1 (ProverX64V3Clmul.Runtime.StackOk.mono hb1.rt.1 (Nat.zero_le _))
    fun st2 hpc2 hrsp2 hd2 hreg2 hdf2 hal ↦ ?_
  have hsv : Regs6 st1.data st2.data := fun r hr ↦
    hreg2 r (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide))
  have hM2 : Mid rt S σ0 m0 σ st2.data := hM.next he hS' (hr1.congr hd2) (fun _ hp ↦ hp)
    (hg1.back hsv hrsp2 (hdf2.trans hg1.2.2.2.2.2.2) rfl)
  have hq2 : Quiet σ st.data st2.data := hq1.trans fun p _ ↦ by rw [hd2]
  have hlow : ((reg st1.data .rdi).setWidth 32) = x.setWidth 32 := by rw [hdi, hx, low_sext]
  refine owalk he hS' hp hM2.run none (fun _ h ↦ nomatch h) w106 0 [(0, 0, 8), (1, 0, 16)] rfl rfl
    (hpc2.trans h.2.2.2) (body_ok hM2.regs) (frame_ok hM2) fun lf hlf st3 h3 hk3 hs3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have hd3 : st3.data.dmem = st2.data.dmem := h3.1.dmem_eq_ro (env_wf he hS' hM2.run fun _ h ↦ nomatch h) rfl
    have hM3 : Mid rt S σ0 m0 σ st3.data := hM2.next he hS' (W := fun _ ↦ False)
      (Run.of_writes hM2.run.rtAt hk3 (fun p _ ↦ by rw [hd3]) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
        (fun _ _ _ _ h ↦ h) (.of_eq hd3)) (fun _ h ↦ h.elim)
      ⟨h3.1.regs .rsp _ rfl, h3.1.regs .rbp _ rfl, h3.1.regs .rbx _ rfl, h3.1.regs .r12 _ rfl,
        (h3.1.regs .r14 _ rfl).trans (BitVec.add_zero _), h3.1.regs .r15 _ rfl, h3.1.df.trans hM2.regs.2.2.2.2.2.2⟩
    refine cont st3 h3.2.2 hM3 (hq2.trans fun p _ ↦ by rw [hd3]) ?_
    have h0 : (reg st2.data .rax).setWidth 8 ≠ 0#8 :=
      of_decide_eq_false (zero8.symm.trans (eval_of_not_true h3.2.1.1))
    have h4 := Classical.not_not.mp fun h ↦ h0 (hal.mpr h)
    rwa [hlow] at h4
  · refine ret_ok he hM2 h3.1 hk3 (h3.1.sameOutside_within (env_wf he hS' hM2.run fun _ h ↦ nomatch h) rfl) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ h3.2.2 (.inr ⟨?_, ?_⟩)
    · have hw := word_written h3.1 (r := 1) (o := 0) (n := 4) (b := reg m0 .rdi) (sz := 16) rfl (by decide)
        (v := .lit 1) (fun i hi ↦ by
          match i, hi with
          | 0, _ | 1, _ | 2, _ | 3, _ => rfl
          | _ + 4, h => omega) (by simp only [Sym.eval]; decide)
      rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _] at hw
      exact hw
    · refine ⟨(Sym.bin .or .W64 (.bin .shl .W64 (.reg .r13) (.lit 32)) (.lit 2)).eval
          (env m0 st2.data (Host.addrOf (k + 0)).toBitVec none), ?_,
        word_written h3.1 (r := 1) (o := 8) (n := 8) (b := reg m0 .rdi) (sz := 16) rfl (by decide)
          (fun i hi ↦ by
            match i, hi with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
            | _ + 8, h => omega) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))⟩
      -- The code in the high half, the tag `2`.
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide, BitVec.toNat_or, show (4 : Nat) = 2 ^ 2 from rfl,
        Nat.or_mod_two_pow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (BitVec.ofNat 64 2).toNat % 2 ^ 2 = 2 by decide,
        show ∀ x : Nat, (x * 2 ^ 32) % 2 ^ 64 % 2 ^ 2 = 0 by omega]
      rfl

/-- **The loop**, `n` bounding the interrupted calls. -/
theorem open_loop (he : Pre rt S σ0 m0) (hS : 80 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hL : Calls R S0 e P K)
    (hP : ∀ σ m, Run rt σ0 σ (Wo S m0) m0 m → P m.dmem (reg m0 .rsi)) :
    ∀ (n : Nat) (σ : RtState) (st : MachineState), R.Left σ st.data.dmem n → st.pc = Host.addrOf (k + 89) →
      Mid rt S σ0 m0 σ st.data → Eventually (step1 Host.exe) (GoalK K rt S σ0 m0) st := by
  have hS' : 80 ≤ S := Nat.le_trans (Nat.le_add_right 80 S0) hS
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro σ st hn hpc hM
  -- The call of `open64`.
  refine owalk he hS' hp hM.run none (fun _ h ↦ nomatch h) w89 95 [(0, 0, 8), (2, 0, 8)] rfl rfl hpc
    (body_ok hM.regs) (frame_ok hM) fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hr1, hq1⟩ := walk_run' he hS' hM hk hs (os_loc he hS' (h.1.sameOutside_within (env_wf he hS' hM.run fun _ h ↦ nomatch h) rfl))
  have hrsp1 : rspOf st1.data = fo m0 := (h.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hg1 : Regs m0 (fo m0) st1.data := ⟨hrsp1, h.1.regs .rbp _ rfl, h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl,
    (h.1.regs .r14 _ rfl).trans (BitVec.add_zero _), h.1.regs .r15 _ rfl, h.1.df.trans hM.regs.2.2.2.2.2.2⟩
  have hb1 := call_base he hS hM hr1 hrsp1 hg1.2.2.2.2.2.2
  have hdi : reg st1.data .rdi = reg m0 .rsi := by
    refine (h.1.regs .rdi _ rfl).trans ((load_eval rfl (hM.saved (16, reg m0 .rsi) (by simp [saves]))).trans ?_)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrun1 := hM.run.trans (hr1.mono fun p hp ↦ hp.elim (Lo.wo he.base) .inr)
  refine Eventually.bind (Spec.apply (hL.open64 σ) h.2.2.1 ⟨⟨hb1.rt, hb1.df, hb1.img.1⟩,
    by rw [hdi]; exact path_ok he hS hrun1 hrsp1, by rw [hdi]; exact hP _ _ hrun1⟩)
    fun st2 ⟨hpc2, hrsp2, ⟨σ', hpost, hgift, hlive, hhole, hag, hK⟩, hdf2⟩ ↦ ?_
  have hr2 : Run rt σ σ' (fun p ↦ Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p) st1.data st2.data :=
    Run.of_post hpost hgift hlive hhole (fun p hp ↦ .inl (hp.elim (call_scr he hS hrsp1) False.elim))
      (hb1.os_post hpost fun _ h ↦ h.elim)
  have hM2 : Mid rt S σ0 m0 σ' st2.data :=
    hM.next he hS' (hr1.trans hr2) (fun _ hp ↦ hp) (hg1.back hpost.1.1 hrsp2 hdf2 rfl)
  -- Its result.
  refine owalk he hS' hp hM2.run none (fun _ h ↦ nomatch h) w95 98 [(0, 0, 8), (1, 0, 16)] rfl rfl
    (hpc2.trans h.2.2.2) (body_ok hM2.regs) (frame_ok hM2) fun lf hlf st3 h3 hk3 hs3 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · refine ret_ok he hM2 h3.1 hk3 (h3.1.sameOutside_within (env_wf he hS' hM2.run fun _ h ↦ nomatch h) rfl) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ h3.2.2 (.inl ⟨?_, (reg st2.data .rax).setWidth 32, ?_, ?_⟩)
    rotate_left
    · -- The descriptor, the low half of RAX.
      refine wordAt_of_digits (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ ?_
      have hw := h3.1.bytesAt_write (r := 1) (o := 4) (n := 4) (b := reg m0 .rdi) (sz := 16) rfl (by decide)
        (v := .un .trunc .W32 (.reg .rax)) (fun i hi ↦ by
          match i, hi with
          | 0, _ | 1, _ | 2, _ | 3, _ => rfl
          | _ + 4, h => omega) i (by simpa using hi)
      simp only [List.getElem_map, List.getElem_range] at hw
      rw [hw]
      refine congrArg some (UInt8.toNat_inj.mp ?_)
      show (UInt8.ofNat ((((reg st2.data .rax).setWidth 32).setWidth 64).toNat / 2 ^ (8 * i))).toNat = _
      simp only [UInt8.toNat_ofNat', BitVec.toNat_setWidth]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega
      | _ + 4, h => omega
    · have hs4 := h3.1.sameOutside_within (env_wf he hS' hM2.run fun _ h ↦ nomatch h) (lim := [(1, 0, 16)]) rfl
      refine hL.frame _ _ _ _ (hK fun h0 ↦ ?_) fun p hp ↦ hs4 p fun ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ ?_
      · refine beq_eq_false_iff_ne.mp (eval_of_not_true h3.2.1.1) (h0.trans ?_)
        show _ = (BitVec.ofNat 64 18446744073709551615).setWidth 32
        rw [ofNat_neg_one (by decide)]
        decide
      · rw [List.mem_singleton] at hq
        subst hq
        cases hb
        obtain ⟨i, hi, rfl⟩ := inRange_off (a := reg m0 .rdi) (n := 16) (p := p) (by
          rw [Sym.inRange_iff he.res.2.1]
          simp only at h4 h5
          omega)
        exact hM2.run.not_own (he.res.1 i hi) (he.res.2.2 i hi).1 hp
    have hw := word_written h3.1 (r := 1) (o := 0) (n := 4) (b := reg m0 .rdi) (sz := 16) rfl (by decide)
      (v := .lit 0) (fun i hi ↦ by
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
        | _ + 4, h => omega) (by simp only [Sym.eval]; decide)
    rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _] at hw
    exact hw
  -- `-1`: the error.
  have hax : (reg st2.data .rax).setWidth 32 = -1#32 := by
    have h1 := eval_of_not_false h3.2.1.1
    have h2 : (reg st2.data .rax).setWidth 32 = (BitVec.ofNat 64 18446744073709551615).setWidth 32 := beq_iff_eq.mp h1
    rw [h2, ofNat_neg_one (by decide)]
    decide
  have hs3' := h3.1.sameOutside_within (env_wf he hS' hM2.run fun _ h ↦ nomatch h) (lim := [(0, 0, 8), (2, 0, 8)]) rfl
  obtain ⟨hr3, hq3⟩ := walk_run' he hS' hM2 hk3 hs3'
    (os_loc he hS' (h3.1.sameOutside_within (env_wf he hS' hM2.run fun _ h ↦ nomatch h) rfl))
  have hrsp3 : rspOf st3.data = fo m0 := (h3.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hg3 : Regs m0 (fo m0) st3.data := ⟨hrsp3, h3.1.regs .rbp _ rfl, h3.1.regs .rbx _ rfl, h3.1.regs .r12 _ rfl,
    (h3.1.regs .r14 _ rfl).trans (BitVec.add_zero _), h3.1.regs .r15 _ rfl, h3.1.df.trans hM2.regs.2.2.2.2.2.2⟩
  have hb3 := call_base he hS hM2 hr3 hrsp3 hg3.2.2.2.2.2.2
  refine Eventually.bind (Spec.apply (hL.errno σ') h3.2.2.1 ⟨hb3.rt, hb3.df, hb3.img.1⟩)
    fun st4 ⟨hpc4, hrsp4, ⟨hs4, hsv4⟩, hax4, hown, hdf4⟩ ↦ ?_
  have hWs : ∀ p, scratch st3.data S0 p → Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p := fun p hp ↦
    .inl (call_scr he hS hrsp3 hp)
  have hown4 : ∀ p, scratch st3.data S0 p → ¬ σ'.own p := fun p hp ↦ hb3.rt.2.2.2.1 p (hb3.scr hp)
  have hr4 : Run rt σ' σ' (fun p ↦ Lo S m0 p ∨ InRange (la hrkOsFunctions) 8 p) st3.data st4.data :=
    (Run.of_writes hr3.rtAt hsv4.2 hs4 hown4 (fun p hp ↦ stackOk_mapped hb3.rt.1 (hb3.scr hp))
      (fun l hl i hi hp ↦ hb3.rt.2.2.2.2.2 l hl i hi (hb3.scr hp)) (hb3.os_same hs4 fun p hp ↦ hb3.os_scr (hb3.scr hp))).mono hWs
  have hM4 : Mid rt S σ0 m0 σ' st4.data :=
    hM2.next he hS' (hr3.trans hr4) (fun _ hp ↦ hp) (hg3.back hsv4.1 hrsp4 hdf4 rfl)
  have hq4 : Quiet σ' st2.data st4.data := hq3.trans (Quiet.of_same hs4 hown4)
  have hex : ∀ a, some e = some a → ErrnoOwned σ' st4.data.dmem a := fun a h ↦ Option.some.inj h ▸ hown
  have hx : (env m0 st4.data (Host.addrOf (k + 0)).toBitVec (some e)).load 7 0 4 =
      BitVec.ofNat 64 (wordOf st4.data.dmem e 4) := load_word (BitVec.add_zero _) (wordAt_self hown.1)
  have key : ∀ st5 : MachineState, st5.pc = Host.addrOf (k + 102) → Mid rt S σ0 m0 σ' st5.data →
      Quiet σ' st4.data st5.data → WordAt st5.data.dmem (la hrkOsFunctions) 8 (la hrkOsTable).toNat →
      reg st5.data .r13 = ((((env m0 st4.data (Host.addrOf (k + 0)).toBitVec (some e)).load 7 0 4).setWidth
        32).signExtend 64).setWidth 64 → Eventually (step1 Host.exe) (GoalK K rt S σ0 m0) st5 :=
    fun st5 hpc5 hM5 hq5 hos h13 ↦ by
      refine open_err he hS hp hi hpc5 hM5 h13 hos fun st6 hpc6 hM6 hq6 h4 ↦ ?_
      have hl : wordOf st4.data.dmem e 4 < 2 ^ 32 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 4) (by decide)
      have h4 := congrArg BitVec.toNat h4
      rw [hx, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := wordOf st4.data.dmem e 4)
        (Nat.lt_trans hl (by decide)), Nat.mod_eq_of_lt hl] at h4
      have hin : Interrupted st2.data.dmem e := by
        unfold Interrupted
        rw [← hq4.errno hown.2.2]
        exact h4
      obtain ⟨n', hn', hl'⟩ := hag ⟨hax, hin⟩ n (hq1.left hn)
      exact ihn n' hn' σ' st6 (((hq4.trans hq5).trans hq6).left hl') hpc6 hM6
  refine owalk he hS' hp hM4.run (some e) hex w98 0 [(0, 0, 8), (2, 0, 8)] rfl rfl (hpc4.trans h3.2.2.2)
    ?_ (frame_ok hM4) fun lf hlf st5 h5 hk5 hs5 ↦ ?_
  · exact ⟨hM4.regs.1, hM4.regs.2.1, hM4.regs.2.2.1, hM4.regs.2.2.2.1,
      hM4.regs.2.2.2.2.1.trans (BitVec.add_zero _).symm, hM4.regs.2.2.2.2.2.1,
      hax4.trans (BitVec.add_zero _).symm, trivial⟩
  have fin : ∀ {S1 : SState}, Match (env m0 st4.data (Host.addrOf (k + 0)).toBitVec (some e)) S1 st5.data →
      S1.reg .rsp = some (.ptr 0 8) → S1.reg .rbp = some (.ptr 0 72) → S1.reg .rbx = some (.label "open64") →
      S1.reg .r12 = some (.lit 438) → S1.reg .r14 = some (.ptr 6 0) → S1.reg .r15 = some (.lit 524288) →
      OsStep st4.data.dmem st5.data.dmem → Mid rt S σ0 m0 σ' st5.data ∧ Quiet σ' st4.data st5.data := fun hm a1 a2 a3 a4 a5 a6 ho ↦
    let ⟨hr5, hq5⟩ := walk_run' he hS' hM4 hk5 hs5 ho
    ⟨hM4.next he hS' hr5 (fun _ hp ↦ hp) ⟨hm.regs .rsp _ a1, hm.regs .rbp _ a2, hm.regs .rbx _ a3, hm.regs .r12 _ a4,
      (hm.regs .r14 _ a5).trans (BitVec.add_zero _), hm.regs .r15 _ a6, hm.df.trans hM4.regs.2.2.2.2.2.2⟩, hq5⟩
  have hos0 : la hrkOsFunctions + BitVec.ofNat 64 0 = la hrkOsFunctions := BitVec.add_zero _
  have hpt : (Sym.ptr 6 0).eval (env m0 st4.data (Host.addrOf (k + 0)).toBitVec (some e)) = la hrkOsTable :=
    BitVec.add_zero _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have hw := word_written h5.1 (r := 2) (o := 0) (n := 8) (b := la hrkOsFunctions) (sz := 8) rfl (Nat.le_refl _)
      (v := .ptr 6 0) (fun i hi ↦ by
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        | _ + 8, h => omega) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rw [hos0, hpt] at hw
    obtain ⟨hM5, hq5⟩ := fin h5.1 rfl rfl rfl rfl rfl rfl (.inr hw)
    exact key st5 h5.2.2 hM5 hq5 hw (h5.1.regs .r13 _ rfl)
  · obtain ⟨hM5, hq5⟩ := fin h5.1 rfl rfl rfl rfl rfl rfl (.of_eq (h5.1.dmem_eq_ro (env_wf he hS' hM4.run hex) rfl))
    refine key st5 h5.2.2 hM5 hq5 ?_ (h5.1.regs .r13 _ rfl)
    rw [h5.1.dmem_eq_ro (env_wf he hS' hM4.run hex) rfl]
    have hmap : Mapped st4.data.dmem (la hrkOsFunctions) 8 := fun i hi ↦
      hM4.run.kept _ ((wr_ok he hS' (r := (la hrkOsFunctions, 8)) (by simp [wr])).2.1 i hi)
        ((wr_ok he hS' (r := (la hrkOsFunctions, 8)) (by simp [wr])).2.2.2 i hi)
    have hw := wordAt_self hmap
    have hl : wordOf st4.data.dmem (la hrkOsFunctions) 8 < 2 ^ 64 :=
      Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
    have hc3 := of_decide_eq_true (eq64.symm.trans (eval_of_not_false h5.2.1.1))
    have hld := ((load_eval (r := 2) (off := 0) (BitVec.add_zero _) hw).symm.trans hc3).trans hpt
    have hv : wordOf st4.data.dmem (la hrkOsFunctions) 8 = (la hrkOsTable).toNat := by
      have := congrArg BitVec.toNat hld
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at this
      exact this
    rw [hv] at hw
    exact hw

/-- **`File::open_c`**, for a path that meets `P` until `open64` is called. -/
theorem open_gen (hS : 80 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hL : Calls R S0 e P K) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 0)) (he : Pre rt S σ0 st.data)
    (hP : ∀ σ m, Run rt σ0 σ (Wo S st.data) st.data m → P m.dmem (reg st.data .rsi)) :
    Eventually (step1 Host.exe) (GoalK K rt S σ0 st.data) st := by
  have hS' : 80 ≤ S := Nat.le_trans (Nat.le_add_right 80 S0) hS
  obtain ⟨h1, h2, h3⟩ := frame_nat he.base hS'
  have hz : ∀ a : BitVec 64, a = a + 0#64 := fun a ↦ (BitVec.add_zero a).symm
  have hrun0 : Run rt σ0 σ0 (Wo S st.data) st.data st.data := Run.refl he.base.rt
  refine owalk he hS' hp hrun0 none (fun _ h ↦ nomatch h) wEntry 0 [(0, 16, 80)] rfl rfl hpc
    ⟨by show rspOf st.data = rspOf st.data - 80#64 + 80#64
        rw [BitVec.sub_add_cancel], hz _, hz _, trivial⟩ (fun _ h ↦ nomatch h) fun lf hlf st1 h hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  have hWs : ∀ p, InLim (env st.data st.data (Host.addrOf (k + 0)).toBitVec none) [(0, 16, 80)] p →
      scratch st.data S p := fun p ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ (by
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    rw [scratch_iff h1]
    simp only at h4 h5
    omega)
  have hrun1 : Run rt σ0 σ0 (Wo S st.data) st.data st1.data :=
    he.base.run_of hk (fun p hp ↦ hs p fun h ↦ hp (.inl (hWs p h))) (fun p hp ↦ hp.wr he.base)
      (he.base.os_same hs fun p h ↦ he.base.os_scr (he.base.scr (hWs p h)))
  -- The frame's words.
  have sv : ∀ (o : Nat) (v : Sym) (x : BitVec 64), o + 8 ≤ 88 →
      (∀ i < 8, findWrite 0 (o + i) wEntry.S0.mem = some (v, i)) →
      v.eval (env st.data st.data (Host.addrOf (k + 0)).toBitVec none) = x →
      WordAt st1.data.dmem (fo st.data + BitVec.ofNat 64 o) 8 x.toNat := fun o v x ho hw hv ↦ by
    have := word_written h.1 (r := 0) (o := o) (n := 8) (b := fo st.data) (sz := 88) rfl ho hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [hv] at this
  have hret : WordAt st1.data.dmem (fo st.data + BitVec.ofNat 64 80) 8 (retOf st.data).toBitVec.toNat := by
    have ht : fo st.data + BitVec.ofNat 64 80 = rspOf st.data := BitVec.sub_add_cancel _ _
    rw [ht]
    have hsc : ∀ i < 8, scratchRet st.data S (rspOf st.data + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [← ht, addr_add]
      exact frame_scr he.base hS' (by omega)
    refine (wordAt_ret fun i hi ↦ stackOk_mapped he.base.rt.1 (hsc i hi)).of_off hs
      fun i hi ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ ?_
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    rw [toNat_add_of_lt (by omega)] at h5
    simp only at h5
    omega
  obtain ⟨n, hn⟩ := R.total σ0 st1.data.dmem hrun1.inv
  refine open_loop he hS hp hi hL hP n σ0 st1 hn h.2.2 ⟨hrun1, ⟨h.1.regs .rsp _ rfl, h.1.regs .rbp _ rfl,
    h.1.regs .rbx _ rfl, h.1.regs .r12 _ rfl, h.1.regs .r14 _ rfl, h.1.regs .r15 _ rfl, h.1.df.trans he.base.df⟩,
    fun q hq ↦ ?_⟩
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sv 16 (.reg .rsi) _ (by decide) (by decide +kernel) rfl
  · exact sv 24 (.ptr 1 0) _ (by decide) (by decide +kernel) (BitVec.add_zero _)
  · exact sv 32 (.reg .rbx) _ (by decide) (by decide +kernel) rfl
  · exact sv 40 (.reg .r12) _ (by decide) (by decide +kernel) rfl
  · exact sv 48 (.reg .r13) _ (by decide) (by decide +kernel) rfl
  · exact sv 56 (.reg .r14) _ (by decide) (by decide +kernel) rfl
  · exact sv 64 (.reg .r15) _ (by decide) (by decide +kernel) rfl
  · exact sv 72 (.reg .rbp) _ (by decide) (by decide +kernel) rfl
  · exact hret

/-- **`File::open_c`** for any path. -/
theorem open_ok (hS : 80 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hL : IoLibc R S0 e) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 0)) (he : Pre rt S σ0 st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 st.data) st :=
  Eventually.mono (open_gen (P := fun _ _ ↦ True) (K := fun _ _ _ ↦ True) hS hp hi
    ⟨hL.errno, fun σ m ⟨h1, h2, _⟩ ↦ Eventually.mono (hL.open64 σ m ⟨h1, h2⟩)
      fun _ ⟨a, b, ⟨σ', p1, p2, p3, p4, p5⟩, p6⟩ ↦ ⟨a, b, ⟨σ', p1, p2, p3, p4, p5, fun _ ↦ trivial⟩, p6⟩,
      fun _ _ _ _ _ _ ↦ trivial⟩ hpc he fun _ _ _ ↦ trivial)
    fun _ ⟨h1, h2, σ, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, ⟨σ, h3⟩, h4, h5, h6.imp_left And.left⟩

end

end

end ProverAsm.Runtime.Topo.OpenAny
