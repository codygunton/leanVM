module

public import ProverAsm.Layout.X64.Build.Wiring.Kit
public import Bridge.ProverAsm.Statement.Runtime.Libc
import ProverAsm.Heavy

/-!
# The bus's wiring in `cpu::prove_execution`: the calls

One lemma for each callee, from a cut with the static regions and none else, to a cut with the static regions: `malloc`,
`__rust_alloc`, `memcpy` and `free`. Each gives the new cut and the new `Run`. All ghosts but the result's stay.
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.Fragment (fragBase)

@[expose] public section

/-! ## Small facts -/

/-- Two ranges with no common byte are apart. -/
theorem apart_of_off {a b : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m) (hn : 0 < n) (hm : 0 < m)
    (h : ∀ q, InRange a n q → ¬InRange b m q) : Apart a n b m := by
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  rw [not_or] at hc
  rcases Nat.le_total a.toNat b.toNat with hl | hl
  · exact h b ((NativeRustcX64.Sym.inRange_iff ha).mpr (by omega))
      ((NativeRustcX64.Sym.inRange_iff hb).mpr (by omega))
  · exact h a ((NativeRustcX64.Sym.inRange_iff ha).mpr (by omega))
      ((NativeRustcX64.Sym.inRange_iff hb).mpr (by omega))

/-- The bytes read are the string there. -/
theorem bytesOf_of {d : DataMem} {p : BitVec 64} {bs : List UInt8} (h : BytesAt d p bs) :
    NativeRustcX64.bytesOf d p bs.length = bs := by
  refine List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun i h1 h2 => ?_
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

/-- The stack of a callee is a stack of fewer bytes. -/
theorem stackOk_zero {m : MachineData} {n : Nat} (h : StackOk m n) : StackOk m 0 := by
  refine ⟨Nat.zero_le _, h.2.1, fun i hi => ?_⟩
  have h1 := h.1
  have := h.2.2 (n + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel, ← BitVec.sub_zero (rspOf m)] at this

/-! ## At a cut -/

/-- **At the cut `c`**, with no facts of its own. -/
abbrev Atc [Host] (k : Nat) (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtC k m0 c (fun _ _ => True) g st

theorem atc_of [Host] {k : Nat} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (h : AtC k m0 c P g st) : Atc k m0 c g st :=
  ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, trivial⟩

/-- The ghosts after a call with a result. -/
theorem gC_res [Host] {σs : List (Nat × Sym)} {env : Env} {d2 : MachineData} {r : Reg64} {j : Nat} :
    gC σs [(r, j)] [] env d2 j = d2.regs.get64 r ∧
      ∀ i, i ≠ j → gC σs [(r, j)] [] env d2 i = gOf σs env i := by
  constructor
  · simp [gC]
  · intro i hi
    simp [gC, hi.symm, gOf]

theorem gC_none [Host] {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {d d2 : MachineData} (i : Nat) :
    gC [] [] [] (A.envAt k g d) d2 i = g i := by
  simp only [gC, List.find?_nil]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt txt' : List (BitVec 64 × List UInt8)} {A B : Cut2}
  {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState} {σs : List (Nat × Sym)} {rs : List (Nat × Nat)}

/-- The data that a call's leaf gives: its state is as the walk says, the callee is `l`, and the cut `B` is at the
return. -/
structure CallAt (k : Nat) (m0 : MachineData) (A B : Cut2) (g : Nat → BitVec 64) (st st1 : MachineState) (Sy : SState)
    (l : Label) (res : List (Reg64 × Nat)) (σs : List (Nat × Sym) := []) (rs : List (Nat × Nat) := []) : Prop where
  at_ : Atc k m0 A g st
  rs : A.rs = rsS ++ rs
  labels : A.labels = labS
  m : Match (A.envAt k g st.data) Sy st1.data
  pc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)
  rsp : Sy.reg .rsp = some (.ptr 0 0)
  ok : callOk2 σs res [] A B B.rs.length Sy limF [] [] = true
  aliases : B.aliases = []
  bounds : B.bounds = []

theorem CallAt.run {l : Label} {res : List (Reg64 × Nat)} (hc : CallAt k m0 A B g st st1 Sy l res σs rs)
    (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (h : Run rt S σ0 m0 old new txt σ st.data) :
    Run rt S σ0 m0 old new txt σ st1.data ∧ rspOf st1.data = fragBase m0 := by
  have h17 : A.rs[0]? = some (17, 2896) := by rw [hc.rs]; rfl
  have hw : writesWithin Sy limF = true := by
    have := hc.ok
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  exact ⟨h.leafF h0 hS hc.at_ h17 hc.m hw, call_rsp hc.at_ h17 hc.m hc.rsp⟩

/-- **The return**, for a callee whose changes are `CallCh`, and that changes no region past the static ones. -/
theorem CallAt.back {l : Label} {res : List (Reg64 × Nat)} (hc : CallAt k m0 A B g st st1 Sy l res σs rs)
    (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S) (h : Run rt S σ0 m0 old new txt σ st1.data)
    (hd : rspOf st1.data = fragBase m0) {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    {PB : (Nat → BitVec 64) → MachineData → Prop}
    (hQ : ∀ d2 : MachineData, Qc st1.data d2 →
      (∀ r, calleeSaved r = true → d2.regs.get64 r = st1.data.regs.get64 r) ∧
      SameOutside st1.data.dmem d2.dmem (CallCh σ Sr st1.data) ∧
      (∀ x ∈ rs, ∀ i < x.2, d2.dmem.get? (g x.1 + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (g x.1 + BitVec.ofNat 64 i)) ∧
      PB (gC σs res [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtC k m0 B PB g' st2) st1 :=
  callC h0 hS hc.at_ hc.rs hc.labels hc.m h hd hc.pc hspec hPc rfl hc.ok
    hc.aliases fun st2 hq => by
      obtain ⟨h1, h2, h3, h4⟩ := hQ st2.data hq
      refine ⟨h1, h2, fun r b n hr hb => ?_, fun q hq => (by rw [hc.bounds] at hq; cases hq), h4⟩
      rw [Cut.regions_get, hc.rs, List.getElem?_append_right (by simpa [rsS] using hr)] at hb
      obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hb
      cases he
      exact h3 x (List.mem_of_getElem? hx)

/-- What an allocation of `n` bytes gives: its result is the ghost `j`. -/
def AllocQ (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (old new : List (BitVec 64 × Nat))
    (txt : List (BitVec 64 × List UInt8)) (g : Nat → BitVec 64) (j n : Nat) (al : BitVec 64 → Prop)
    (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ i, i ≠ j → g' i = g i) ∧ ∃ σ', (g' j = 0 ∧ Run rt S σ0 m0 old new txt σ' d) ∨
    (g' j ≠ 0 ∧ al (g' j) ∧ (g' j, n) ∉ new ∧ Run rt S σ0 m0 old ((g' j, n) :: new) txt σ' d)

theorem allocQ_of (h0 : StartOk rt S σ0 m0) (hrs : ∀ x ∈ rs, (g x.1, x.2) ∈ new) (hS : Sr + 8 ≤ S) (h : Run rt S σ0 m0 old new txt σ st1.data)
    (hd : rspOf st1.data = fragBase m0) {n j : Nat} (hn : 0 < n) {al : BitVec 64 → Prop} {d2 : MachineData}
    {env : Env} {σ' : RtState}
    (hq : Allocated rt Sr σ σ' st1.data d2 (reg d2 .rax) n al) (hdf : d2.df = false) :
    (∀ r, calleeSaved r = true → d2.regs.get64 r = st1.data.regs.get64 r) ∧
      SameOutside st1.data.dmem d2.dmem (CallCh σ Sr st1.data) ∧
      (∀ x ∈ rs, ∀ i < x.2, d2.dmem.get? (g x.1 + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (g x.1 + BitVec.ofNat 64 i)) ∧
      AllocQ rt S σ0 m0 old new txt (gOf σs env) j n al (gC σs [(.rax, j)] [] env d2) d2 := by
  obtain ⟨h1, h2⟩ := h.malloc h0 hS hd hn hq hdf
  refine ⟨hq.1.1.1, h1, fun x hx i hi => ?_, gC_res.2, σ', ?_⟩
  · have hb := hrs x hx
    have hin : InRange (g x.1) x.2 (g x.1 + BitVec.ofNat 64 i) := inRange_lt hi
    obtain ⟨b1, b2⟩ := h.heap.blk hb hin
    refine hq.1.2.2.2.1 _ fun hq' => ?_
    rcases hq' with hq' | hq' | hq' | hq'
    · exact b2 hq'
    · exact (h.far (h0.stk _ (scratch_low h0 hS hd hq').1.1).1).2.2 _ (h.heap.mem_live hb) hin
    · exact hq'
    · exact not_none_of_some b1 hq'
  rw [gC_res.1]
  refine h2.imp_right fun ⟨h3, h4, h5⟩ => ⟨h3, h4, fun hm => ?_, h5⟩
  rcases hq.2.1 with ⟨h6, -⟩ | ⟨-, -, -, h6⟩
  · exact h3 h6
  · have hdj : LiveDisjoint σ' := hq.1.2.2.1.2.1
    unfold LiveDisjoint at hdj
    rw [h6] at hdj
    have := (List.pairwise_cons.mp hdj).1 _ (h.heap.mem_live hm)
    unfold Apart at this
    dsimp only at this
    omega

/-- **`malloc`** of `n` bytes. -/
theorem malloc_call {j n : Nat} (hc : CallAt k m0 A B g st st1 Sy "malloc" [(.rax, j)] σs rs) (hrs : ∀ x ∈ rs, (g x.1, x.2) ∈ new) (h0 : StartOk rt S σ0 m0)
    (hS : Sr + 8 ≤ S) (hspec : MallocSpec rt Sr) (h : Run rt S σ0 m0 old new txt σ st.data)
    (hdi : Sy.reg .rdi = some (.lit n)) (hn : 0 < n) (hn2 : n < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', Atc k m0 B g' st2 ∧
      AllocQ rt S σ0 m0 old new txt (gOf σs (A.envAt k g st.data)) j n (MallocAligned n) g' st2.data) st1 := by
  obtain ⟨h1, hd⟩ := hc.run h0 (by omega) h
  have e : (reg st1.data .rdi).toNat = n := by
    rw [show reg st1.data .rdi = _ from hc.m.regs _ _ hdi]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn2]
  refine (hc.back h0 hS h1 hd (hspec σ) ⟨h1.pre h0 hS hd, by omega, h1.df⟩
    (PB := AllocQ rt S σ0 m0 old new txt (gOf σs (A.envAt k g st.data)) j n (MallocAligned n)) fun d2 ⟨⟨σ', hq⟩, hdf⟩ => ?_).mono
      fun _ ⟨g', h⟩ => ⟨g', atc_of h, h.p⟩
  rw [e] at hq
  exact allocQ_of h0 hrs hS h1 hd hn hq hdf

/-- **`__rust_alloc`** of `n` bytes with the alignment 8. -/
theorem rust_alloc_call {j n : Nat} (hc : CallAt k m0 A B g st st1 Sy rustAllocLabel [(.rax, j)] σs rs)
    (hrs : ∀ x ∈ rs, (g x.1, x.2) ∈ new) (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S) (hspec : RustAllocSpec rt Sr)
    (h : Run rt S σ0 m0 old new txt σ st.data) (hdi : Sy.reg .rdi = some (.lit n))
    (hsi : Sy.reg .rsi = some (.lit 8)) (hn : 0 < n) (hn2 : n < 2 ^ 64) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', Atc k m0 B g' st2 ∧
      AllocQ rt S σ0 m0 old new txt (gOf σs (A.envAt k g st.data)) j n (fun p => p.toNat % 8 = 0) g' st2.data) st1 := by
  obtain ⟨h1, hd⟩ := hc.run h0 (by omega) h
  have e : (reg st1.data .rdi).toNat = n := by
    rw [show reg st1.data .rdi = _ from hc.m.regs _ _ hdi]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn2]
  have e2 : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hc.m.regs _ _ hsi]
    rfl
  refine (hc.back h0 hS h1 hd (hspec σ) ⟨h1.pre h0 hS hd, by omega, by rw [e2]; exact ⟨3, rfl⟩, h1.df⟩
    (PB := AllocQ rt S σ0 m0 old new txt (gOf σs (A.envAt k g st.data)) j n (fun p => p.toNat % 8 = 0)) fun d2 ⟨⟨σ', hq⟩, hdf⟩ => ?_).mono
      fun _ ⟨g', h⟩ => ⟨g', atc_of h, h.p⟩
  rw [e, e2] at hq
  exact allocQ_of h0 hrs hS h1 hd hn hq hdf

/-- **`free`** of a block that was live at the start. -/
theorem free_old {b : BitVec 64 × Nat} (hc : CallAt k m0 A B g st st1 Sy "free" []) (h0 : StartOk rt S σ0 m0)
    (hS : Sr + 8 ≤ S) (hspec : FreeSpec rt Sr) (h : Run rt S σ0 m0 old new txt σ st.data) {s : Sym}
    (hdi : Sy.reg .rdi = some s) (hs : s.eval (A.envAt k g st.data) = b.1) (hb : b ∈ σ0.live) (hbo : b ∉ old) :
    Eventually (step1 Host.exe) (fun st2 => Atc k m0 B g st2 ∧ ∃ σ', Run rt S σ0 m0 (b :: old) new txt σ' st2.data)
      st1 := by
  obtain ⟨h1, hd⟩ := hc.run h0 (by omega) h
  have e : reg st1.data .rdi = b.1 := (hc.m.regs _ _ hdi).trans hs
  refine (hc.back h0 hS h1 hd (hspec σ b.2) ⟨h1.freePre h0 hS hd e ((h1.heap.live b).mpr (.inl ⟨hb, hbo⟩)), h1.df⟩
    (PB := fun g' d => g' = g ∧ ∃ σ', Run rt S σ0 m0 (b :: old) new txt σ' d) fun d2 ⟨hq, hdf⟩ => ?_).mono
      fun _ ⟨g', h⟩ => ⟨h.p.1 ▸ atc_of h, h.p.2⟩
  obtain ⟨h3, h4⟩ := h1.take h0 hS hd hb hbo e hq hdf
  refine ⟨?_, h3, (fun x hx => absurd hx List.not_mem_nil), funext gC_none, h4⟩
  obtain ⟨_, ⟨-, h5, -⟩ | ⟨-, h5, -⟩, -⟩ := hq
  · exact h5.1.1
  · exact h5.1.1

/-- **`free`** of a new block. -/
theorem free_new {b : BitVec 64 × Nat} (hc : CallAt k m0 A B g st st1 Sy "free" []) (h0 : StartOk rt S σ0 m0)
    (hS : Sr + 8 ≤ S) (hspec : FreeSpec rt Sr) (h : Run rt S σ0 m0 old new txt σ st.data) {s : Sym}
    (hdi : Sy.reg .rdi = some s) (hs : s.eval (A.envAt k g st.data) = b.1) (hb : b ∈ new)
    {new' : List (BitVec 64 × Nat)} (hnew : ∀ x, x ∈ new' ↔ x ∈ new ∧ x ≠ b)
    (ht : ∀ t ∈ txt', t ∈ txt ∧ ∃ x ∈ new', TxtIn t x) :
    Eventually (step1 Host.exe) (fun st2 => Atc k m0 B g st2 ∧ ∃ σ', Run rt S σ0 m0 old new' txt' σ' st2.data)
      st1 := by
  obtain ⟨h1, hd⟩ := hc.run h0 (by omega) h
  have e : reg st1.data .rdi = b.1 := (hc.m.regs _ _ hdi).trans hs
  refine (hc.back h0 hS h1 hd (hspec σ b.2) ⟨h1.freePre h0 hS hd e (h1.heap.mem_live hb), h1.df⟩
    (PB := fun g' d => g' = g ∧ ∃ σ', Run rt S σ0 m0 old new' txt' σ' d) fun d2 ⟨hq, hdf⟩ => ?_).mono
      fun _ ⟨g', h⟩ => ⟨h.p.1 ▸ atc_of h, h.p.2⟩
  obtain ⟨h3, h4⟩ := h1.free h0 hS hd hb e hq hdf hnew ht
  refine ⟨?_, h3, (fun x hx => absurd hx List.not_mem_nil), funext gC_none, h4⟩
  obtain ⟨_, ⟨-, h5, -⟩ | ⟨-, h5, -⟩, -⟩ := hq
  · exact h5.1.1
  · exact h5.1.1

/-- **`memcpy`** of the string `bs`, `n` bytes, to the offset `o` of a new block. The strings of `txt'` are strings of
`txt` that lie off the target, or the copy. -/
theorem memcpy_call {b : BitVec 64 × Nat} {o n : Nat} {p : BitVec 64} {bs : List UInt8}
    (hc : CallAt k m0 A B g st st1 Sy "memcpy" []) (h0 : StartOk rt S σ0 m0) (hS : Sr + 8 ≤ S)
    (hspec : MemcpySpec Sr) (h : Run rt S σ0 m0 old new txt σ st.data) {s1 s2 : Sym}
    (hdi : Sy.reg .rdi = some s1) (hs1 : s1.eval (A.envAt k g st.data) = b.1 + BitVec.ofNat 64 o)
    (hsi : Sy.reg .rsi = some s2) (hs2 : s2.eval (A.envAt k g st.data) = p)
    (hdx : Sy.reg .rdx = some (.lit n)) (hn : bs.length = n) (hn0 : 0 < n) (hb : b ∈ new) (ho : o + n ≤ b.2)
    (hp : NoWrap p n) (hoff : ∀ q, InRange p n q → ¬InRange b.1 b.2 q) (hbs : ∀ σ d, Run rt S σ0 m0 old new txt σ d → BytesAt d.dmem p bs)
    (ht : ∀ t ∈ txt', t = (b.1 + BitVec.ofNat 64 o, bs) ∨ t ∈ txt ∧ ∀ i < t.2.length,
      ¬InRange (b.1 + BitVec.ofNat 64 o) n (t.1 + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st2 => Atc k m0 B g st2 ∧ Run rt S σ0 m0 old new txt' σ st2.data) st1 := by
  obtain ⟨h1, hd⟩ := hc.run h0 (by omega) h
  have hl := h1.heap.rtAt.2.1.2.2 b (h1.heap.mem_live hb)
  have hnw : b.1.toNat + b.2 ≤ 2 ^ 64 := hl.2.1
  have hb2 : b.2 < 2 ^ 63 := hl.2.2.2.1
  have e1 : reg st1.data .rdi = b.1 + BitVec.ofNat 64 o := (hc.m.regs _ _ hdi).trans hs1
  have e2 : reg st1.data .rsi = p := (hc.m.regs _ _ hsi).trans hs2
  have e3 : (reg st1.data .rdx).toNat = n := by
    rw [show reg st1.data .rdx = _ from hc.m.regs _ _ hdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin : ∀ i < n, InRange b.1 b.2 (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt (by omega)
  have hin' : ∀ q, InRange (b.1 + BitVec.ofNat 64 o) n q → InRange b.1 b.2 q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (b.1 + BitVec.ofNat 64 o, n)) hq
    exact hin i hi
  have hby := hbs σ _ h1
  have hsrc : Mapped st1.data.dmem p n := fun i hi => by
    rw [hby i (by omega)]
    rfl
  have hpre := h1.pre h0 hS hd
  have hDn : NoWrap (b.1 + BitVec.ofNat 64 o) n := by
    unfold NoWrap
    by_cases hz : n = 0
    · subst hz
      exact Nat.le_of_lt (BitVec.isLt _)
    · rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hscr : ∀ q, scratchRet st1.data Sr q → ¬InRange b.1 b.2 q := fun q hq hq' =>
    (h1.far (h0.stk q (scratch_stk h0 hS hd hq).1).1).2.2 b (h1.heap.mem_live hb) hq'
  have hstk := hpre.1
  have hsub : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf st1.data).toNat - Sr :=
    Fragment.sub_toNat hstk.1
  have hlow : ∀ q, scratch st1.data Sr q → scratchRet st1.data Sr q := fun q hq => by
    have h3 := hstk.1
    have h4 := hstk.2.1
    unfold scratch at hq
    unfold scratchRet
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega)] at hq ⊢
    omega
  refine (hc.back h0 hS h1 hd hspec ⟨⟨stackOk_zero hstk, ?_, ?_, ?_, ?_, ?_, ?_⟩, hstk, h1.df⟩
    (PB := fun g' d => g' = g ∧ Run rt S σ0 m0 old new txt' σ d) fun d2 ⟨hq, hdf⟩ => ?_).mono
      fun _ ⟨g', h⟩ => ⟨h.p.1 ▸ atc_of h, h.p.2⟩
  · rw [e1, e3]
    exact fun i hi => (h1.heap.blk hb (hin i hi)).1
  · rw [e2, e3]
    exact hsrc
  · rw [e1, e3]
    exact hDn
  · rw [e2, e3]
    exact hp
  · rw [e1, e2, e3]
    exact apart_of_off hDn hp hn0 hn0 fun q hq hq' => hoff q hq' (hin' q hq)
  · rw [e1, e3]
    refine apart_of_off hDn hstk.2.1 hn0 (by decide) fun q hq hq' => hscr q ?_ (hin' q hq)
    have h3 := hstk.1
    have h4 := hstk.2.1
    unfold scratchRet
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq'
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hsub]; omega)]
    omega
  · obtain ⟨⟨d, ⟨-, hby2, hso, hsv⟩, hso2⟩, hk⟩ := hq
    rw [e1, e2, e3] at hby2
    rw [e1, e3] at hso
    have hW : SameOutside st1.data.dmem d2.dmem fun q => InRange (b.1 + BitVec.ofNat 64 o) n q ∨
        scratch st1.data Sr q := fun q hn => (hso2 q fun hq => hn (.inr hq)).trans (hso q fun hq => hn (.inl hq))
    refine ⟨hsv.1, hW.mono fun q hq => ?_, (fun x hx => absurd hx List.not_mem_nil), funext gC_none, h1.write h0 hW hk (hdf.trans h1.df.symm) (fun q hq => ?_)
      fun t hts => ?_⟩
    · rcases hq with hq | hq
      · exact .inr (.inr (.inl ⟨b, h1.heap.mem_live hb, hin' q hq⟩))
      · exact .inr (.inl hq)
    · rcases hq with hq | hq
      · exact .inr ⟨b, hb, hin' q hq⟩
      · exact .inl (scratch_low h0 hS hd hq).1
    · rcases ht t hts with rfl | ⟨hm, ho'⟩
      · refine .inr ⟨⟨b, hb, o, rfl, by dsimp only; omega⟩, fun i hi => ?_⟩
        dsimp only at hi ⊢
        have hi' : i < n := by omega
        rw [hso2 _ fun hq => hscr _ (hlow _ hq) (hin i hi')]
        have hbb := bytesOf_of hby
        rw [hn] at hbb
        rw [hbb] at hby2
        exact hby2 i hi
      · exact .inl ⟨hm, fun i hi hq => hq.elim (ho' i hi) fun hq =>
          h1.txt_stk h0 hm hi (scratch_low h0 hS hd hq).1⟩

end

end

end ProverAsm.Layout.X64.Wiring
