module

public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Whir.X64.PcsOpen.Body
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.X64.NullFrom
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import Bridge.ProverAsm.Statement.RawVec

/-!
# The steps of `pcs::open`

What each segment of `pcs::open` uses, stated once: a leaf at the next cut (`next`), a leaf at the stop of a failed
allocation (`stop_leaf`), and the calls of `malloc`, `free`, `memcpy` and `grow_one` (`malloc_call`, `free_call`,
`memcpy_call`, `grow_call`). Each call's lemma takes the checked edge and gives the heap after the call; the segment
gives the next cut's facts from it. `cutOk` is what every cut satisfies, by its text.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (stackRegion VecHdr)
open ProverAsm.Bus.X64 (word_of_usizeAt usizeAt_of_wordAt)
open ProverAsm.Contract.Whir

set_option Elab.async false

@[expose] public section

/-- The ranges `L` are in the frame below the return address, or in born regions. -/
def limOk (A : Cut2) (L : List (Nat × Nat × Nat)) : Bool :=
  L.all fun q => decide (0 < q.2.2) && ((q.1 == 0 && decide (q.2.2 ≤ 336)) ||
    (A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1)))

/-- What every cut of the body satisfies. -/
def cutOk (A : Cut2) : Bool :=
  decide (A.rs.take 6 = baseRs) && A.dirty.contains dF && decide (A.bounds = alB) && limOk A A.dirty &&
    (List.range 6).all fun r => !A.born.contains r

theorem cutOk_spec {A : Cut2} (h : cutOk A = true) : A.rs.take 6 = baseRs ∧ dF ∈ A.dirty ∧ A.bounds = alB ∧
    limOk A A.dirty = true ∧ ∀ r < 6, r ∉ A.born := by
  simp only [cutOk, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

set_option linter.deprecated false in
/-- The first six regions of a cut. -/
theorem rs_low {A : Cut2} (h : A.rs.take 6 = baseRs) {r : Nat} (hr : r < 6) : A.rs[r]? = baseRs[r]? := by
  rw [← h, List.getElem?_take, if_pos hr]

/-- The ghosts below 21 that `σ` leaves. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : σ.all (fun q => decide (21 ≤ q.1)) = true) {env : Env}
    {j : Nat} (hj : j < 21) : gOf σ env j = env.vars j := by
  have : sv σ j = .var j := by
    unfold sv
    have hn : σ.lookup j = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have := List.all_eq_true.mp hσ q hq
      simp only [decide_eq_true_eq] at this
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [hn]
    rfl
  unfold gOf
  rw [this]
  rfl

/-- The ghosts below 21 that a call leaves. -/
theorem gC_low [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : σ.all (fun q => decide (21 ≤ q.1)) = true)
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hx : (exOf res resM).all (fun j => decide (21 ≤ j)) = true) {env : Env} {d : MachineData} {j : Nat} (hj : j < 21) :
    gC σ res resM env d j = env.vars j := by
  refine (gC_gok σ res resM env d j ?_).trans (gOf_low hσ hj)
  rw [List.contains_eq_mem, decide_eq_false_iff_not]
  intro hm
  have := List.all_eq_true.mp hx j hm
  simp only [decide_eq_true_eq] at this
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st1 : MachineState}
  {old new new' : List (BitVec 64 × Nat)} {txt txt' : List (BitVec 64 × List UInt8)}

/-- **At a cut** of the body. -/
abbrev AtC (a : PcsOpenArgs) (m0 : MachineData) (k : Nat) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 336 (Out a m0) NoH A P g st (rtRel (Out a m0))

/-- The born regions of a cut lie in the blocks `new`. -/
def BornIn (A : Cut2) (g : Nat → BitVec 64) (new : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ A.born, ∀ b n, (A.regions g)[r]? = some (b, n) → ∃ x ∈ new, ∀ i < n, InRange x.1 x.2 (b + BitVec.ofNat 64 i)

omit [Host] in
theorem BornIn.nil (h : A.born = []) : BornIn A g new := fun r hr => by rw [h] at hr; cases hr

omit [Host] in
theorem limOk_spec (hcA : cutOk A = true) {L : List (Nat × Nat × Nat)} (hL : limOk A L = true)
    {q : Nat × Nat × Nat} (hq : q ∈ L) : (A.rs[q.1]? = some (17, 344) ∧ q.2.2 ≤ 336) ∨
      (q.1 ∈ A.born ∧ ∃ b n, (A.regions g)[q.1]? = some (b, n) ∧ q.2.2 ≤ n) := by
  have h := List.all_eq_true.mp hL q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at h
  obtain ⟨hz, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := h
  · exact .inl ⟨by rw [h0]; exact rs_low (cutOk_spec hcA).1 (by decide), h1⟩
  · obtain ⟨b, n, hr, hn⟩ := regions_of_sizeAt (A := A.toCut) (g := g) h1 hz
    exact .inr ⟨h0, b, n, hr, by omega⟩

theorem rangeOk_of (hA : AtC a m0 k A P g st) (hcA : cutOk A = true) (hb : BornIn A g new) {L : List (Nat × Nat × Nat)}
    (hL : limOk A L = true) : ∀ q ∈ L, RangeOk A g new q := by
  intro q hq
  rcases limOk_spec (g := g) hcA hL hq with ⟨h0, h1⟩ | ⟨h0, b, n, hr, hn⟩
  · exact .inl ⟨h0, by omega⟩
  · exact .inr ⟨b, n, hr, hn, hA.wf.noWrap _ _ _ hr, hb _ h0 _ _ hr⟩

/-- **The ranges that a cut and a leaf may have changed** are in the next cut's frame, or outer memory. -/
theorem cov_step (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (hA : AtC a m0 k A P g st) (hcA : cutOk A = true)
    (hcB : cutOk B = true) (h17 : g' 17 = g 17) {L : List (Nat × Nat × Nat)} (hL : limOk A L = true) {d' : MachineData}
        :
    ∀ q, InLim (A.envAt k g st.data) L q ∨ False → InLim (B.envAt k g' d') B.dirty q ∨ False ∨ Out a m0 q :=
  cov_out hE hS (old := []) (fun _ h => absurd h List.not_mem_nil) h17 (rs_low (cutOk_spec hcB).1 (by decide))
    (cutOk_spec hcB).2.1 fun q hq => (limOk_spec (g := g) hcA hL hq).imp id fun ⟨h0, b, n, hr, hn⟩ b' n' hr' => by
      rw [hr, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact ⟨hn, hA.wf.noWrap _ _ _ hr, fun i hi => (hA.born _ h0 _ _ hr i hi).symm.imp
        (fun h => .inr (.inl (by rw [h]; rfl))) id⟩

/-- The bounds of a cut are the frame's alignments. -/
theorem bounds_step (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (hf : Fixed m0 336 g) (hcB : cutOk B = true)
    (h17 : g' 17 = g 17) {d' : MachineData} : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d')).toNat < q.2 := by
  rw [(cutOk_spec hcB).2.2.1]
  refine al_ok hE hS ?_
  rw [Env.base_eq (show (B.envAt k g' d').regions[0]? = some (g' 17, 344) from by
    show (B.regions g')[0]? = _
    rw [Cut.regions_get, rs_low (cutOk_spec hcB).1 (by decide)]; rfl), h17]
  exact base17 hf

omit [Host] in
theorem limOk_append {L L' : List (Nat × Nat × Nat)} (h : limOk A L = true) (h' : limOk A L' = true) :
    limOk A (L ++ L') = true := by
  unfold limOk at *
  rw [List.all_append, h, h']
  rfl

/-- **A leaf at the next cut.** -/
theorem next (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p :
        Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p Sy lim = true)
    (hck : (cutOk A && cutOk B && limOk A lim && σ.all fun q => decide (21 ≤ q.1)) = true)
    (hfr : Fresh2 m0 st1.data (Out a m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st1.data) : AtC a m0 k B P' (gOf σ (A.envAt k g st.data)) st1 := by
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨⟨hcA, hcB⟩, hl⟩, hσ⟩ := hck
  have h17 : gOf σ (A.envAt k g st.data) 17 = g 17 := gOf_low hσ (by decide)
  exact hA.next_out hm hpc hok hfr hal (bounds_step hE hS hA.fixed hcB h17)
    (cov_step hE hS hA hcA hcB h17 (limOk_append (cutOk_spec hcA).2.2.2.1 hl)) hP

/-! ## The stops of a failed allocation -/

/-- **A leaf at the block of a failed allocation**: the block's walk ends at the call of a stop entry, with a layout's
alignment in RDI when that is `raw_vec::handle_error`. -/
theorem stop_leaf (hp : NativeRustcX64.Placed ProverX64V3Clmul.Whir.PcsOpen.code k) (hE : Entry rt S σ0 a m0) (hS : 336
    ≤ S)
    (hA : AtC a m0 k A P g st) (hcA : cutOk A = true) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {i j : Nat} {r : List (Reg64 × Sym)} (hpc : st1.pc = Host.addrOf (k + i))
    (hok : edgeOk2 [] A (stopC i j r) 1 Sy [] = true) {l : Label} {Sz : SState} {cs : List (SBool × Bool)}
    {jt : List (Nat × Nat)} {cuts : List Nat}
    (hw : run ProverX64V3Clmul.Whir.PcsOpen.code jt cuts (stopC i j r).i (stopC i j r).S = some [⟨cs, Sz, .call l j⟩])
    (hl : l = handleAllocErrorLabel ∨ (l = rawVecHandleErrorLabel ∧ Sz.reg .rdi = some (.lit 8))) :
    Eventually (step1 Host.exe) AllocStop st1 := by
  have hB : At2 k m0 336 (Out a m0) NoH (stopC i j r) (fun _ _ => True) (gOf [] (A.envAt k g st.data)) st1
      (rtRel (Out a m0)) := by
    refine hA.next_out (B := stopC i j r) (H' := NoH) (σ := []) (p := 1) (lim := []) hm hpc hok
      (fresh2_none (B := stopC i j r) (Nat.le_refl 1)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (fun q hq => ?_) trivial
    refine cov_out hE hS (old := []) (fun _ h => absurd h List.not_mem_nil) (g := g) (A := A) rfl rfl
      (List.mem_singleton_self _) (fun q hq => (limOk_spec (g := g) hcA (L := A.dirty ++ [])
        (limOk_append (cutOk_spec hcA).2.2.2.1 rfl) hq).imp id fun ⟨h0, b, n, hr, hn⟩ b' n' hr' => ?_) q hq
    rw [hr, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨hn, hA.wf.noWrap _ _ _ hr, fun i hi => (hA.born _ h0 _ _ hr i hi).symm.imp
      (fun h => .inr (.inl (by rw [h]; rfl))) id⟩
  refine hB.walk hp hw ⟨rfl, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ => .done _ ?_, trivial⟩
  rcases hl with rfl | ⟨rfl, hr⟩
  · exact .inl hpc2.1
  · refine .inr ⟨hpc2.1, ?_⟩
    rw [show reg st2.data .rdi = _ from hm2.regs .rdi _ hr]
    exact (by decide : BitVec.ofNat 64 8 ≠ 0)

/-! ## The names of the stops -/

/-- `RawVec<usize>::grow_one`, as `pcs::open` calls it. -/
def growLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecjE8grow_oneCs2L9M1WNSt1a_8verifier"

/-- **At the return to directive `i` with the data `d`, `malloc` has just answered the null pointer**, on a possible run from the entry. -/
def NullAt (m0 : MachineData) (k i : Nat) (d : MachineData) : Prop := NullFrom ⟨m0, Host.addrOf k⟩ "malloc" ⟨d, Host.addrOf (k + i)⟩

/-- The directives after the five calls of `malloc` before the opening. -/
def mallocRets : List Nat := [47, 59, 169, 209, 229]

/-- **What the stops `Stp` of the run from the entry have to contain**: each stop after a null answer of `malloc`, each one of a call of `grow_one`, and, so that a step need not carry it, each state off the possible runs. -/
structure Names (m0 : MachineData) (k : Nat) (Stp : MachineState → Prop) : Prop where
  lost : ∀ st, ¬ Reaches ⟨m0, Host.addrOf k⟩ st → Stp st
  null : ∀ i ∈ mallocRets, ∀ d st, NullAt m0 k i d → Reaches ⟨d, Host.addrOf (k + i)⟩ st → AllocStop st → Stp st
  grow : ∀ c st, Reaches ⟨m0, Host.addrOf k⟩ c → c.pc = Kraken.label! growLabel → Reaches c st → ProverX64V3Clmul.Runtime.AllocAbort st → Stp st

/-- A null answer, and the run on to a stop. -/
theorem Names.stop {m0 : MachineData} {k i : Nat} {Stp Q : MachineState → Prop} {st st1 : MachineState} (h : Names m0 k Stp) (hi : i ∈ mallocRets) (hpc : st.pc = Host.addrOf (k + i)) (hN : NullAt m0 k i st.data)
    (hr : Reaches st st1) (hs : Eventually (step1 Host.exe) AllocStop st1) : Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s) st1 :=
  (eventually_reaches hs).mono fun _ ⟨hs, hr1⟩ => .inr (h.null i hi _ _ hN (by rw [← hpc]; exact hr.trans hr1) hs)

/-- A contract's run from a state that the entry reaches. -/
theorem spec_reach {s0 : MachineState} {e : Int64} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} (h : Spec e Pc Qc) :
    Spec e (fun m => Pc m ∧ Reaches s0 ⟨m, e⟩) fun m m' => Qc m m' ∧ rspOf m' = rspOf m + 8#64 ∧ Reaches s0 ⟨m, e⟩ ∧ Reaches ⟨m, e⟩ ⟨m', retOf m⟩ :=
  fun m ⟨hm, hr⟩ => (Spec.reaches h m hm).mono fun _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, hr, h5⟩

/-! ## The calls -/

/-- The regions of a cut are the code's own, or lie in blocks that hold no byte of `Gx`. -/
theorem regs_ok (hA : AtC a m0 k A P g st) (hb : BornIn A g new') {Gx : BitVec 64 → Prop} (hsub : ∀ x ∈ new', x ∈ new)
    (hx : ∀ x ∈ new', ∀ q, InRange x.1 x.2 q → ¬Gx q) (r : Nat) (b : BitVec 64) (n : Nat)
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) (i : Nat) (hi : i < n) :
    InRegions (mineRs a m0) (b + BitVec.ofNat 64 i) ∨
      ∃ x ∈ new, InRange x.1 x.2 (b + BitVec.ofNat 64 i) ∧ ¬Gx (b + BitVec.ofNat 64 i) := by
  by_cases h : r ∈ A.born
  · obtain ⟨x, hx', hin⟩ := hb r h b n hr
    exact .inr ⟨x, hsub x hx', hin i hi, hx x hx' _ (hin i hi)⟩
  · exact .inl (Classical.not_not.mp (hA.outer r b n hr h i hi))

/-- What a call's lemma asks of its edge, but for the edge itself. -/
def callCk (A B : Cut2) (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (Sy : SState)
    (lim clim : List (Nat × Nat × Nat)) : Bool :=
  cutOk A && cutOk B && limOk A lim && limOk A clim && σ.all (fun q => decide (21 ≤ q.1)) &&
    (exOf res resM).all (fun j => decide (21 ≤ j)) && decide (Sy.reg .rsp = some (.ptr 0 0))

/-- A contract with the stops `Stp`: the run returns with `Qc`, or it is at a stop. -/
def RunsTo (Stp : MachineState → Prop) (e : Int64) (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop) :
    Prop :=
  ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
    (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, e⟩

/-- **A call's leaf**: from the effect of the call and the next cut's facts. -/
theorem call_step (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat} {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Stp : MachineState → Prop} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop}
    (hspec : RunsTo Stp (Kraken.Labels.label! l) Pc Qc)
    (hPc : Pc st1.data) (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {p : Nat} {lim clim cp : List (Nat × Nat × Nat)} (hok : callOk2 σ res resM A B p Sy lim clim cp = true)
    (hck : callCk A B σ res resM Sy lim clim = true) {Rc : BitVec 64 → Prop}
    (hB : ∀ d2, Qc st1.data d2 → CallEff (A.envAt k g st.data) (Out a m0) m0 B
        (gC σ res resM (A.envAt k g st.data) d2) p clim Rc st1.data d2 (rtRel (Out a m0)) ∧
      (∀ c ∈ cp, ∀ j < c.2.2, d2.dmem.get? ((B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2).base c.1 +
          BitVec.ofNat 64 j) = st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 d2 (Out a m0) B (gC σ res resM (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ res resM (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtC a m0 k B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  simp only [callCk, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨⟨⟨⟨hcA, hcB⟩, hl⟩, hcl⟩, hσ⟩, hx⟩, -⟩ := hck
  refine hA.callS (Rc := Rc) hm hpc hspec hPc hi hok fun st2 hq => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := hB st2.data hq
  have h17 : gC σ res resM (A.envAt k g st.data) st2.data 17 = g 17 := gC_low hσ hx (by decide)
  exact ⟨h1, h2, h3, h4, bounds_step hE hS hA.fixed hcB h17, fun q hq =>
    (cov_step hE hS hA hcA hcB h17 (limOk_append (limOk_append (cutOk_spec hcA).2.2.2.1 hl) hcl) q hq).imp id
      (Or.imp id .inl), h5⟩

/-- A contract without stops, with any stops. -/
theorem spec_or {e : Int64} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} (h : Spec e Pc Qc)
    {Stp : MachineState → Prop} : RunsTo Stp e Pc Qc :=
  fun m hm => (h m hm).mono fun _ h => .inl h

/-- RSP at the call. -/
theorem call_rsp (hA : AtC a m0 k A P g st) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM lim clim : List (Nat × Nat × Nat)}
    (hck : callCk A B σ res resM Sy lim clim = true) : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 336 := by
  simp only [callCk, Bool.and_eq_true, decide_eq_true_eq] at hck
  exact leaf_rsp hA hm (rs_low (cutOk_spec hck.1.1.1.1.1.1).1 (by decide)) hck.2

omit [Host] in
theorem no_old [Kraken.Labels] {b : BitVec 64 × Nat} : b ∈ ([] : List (BitVec 64 × Nat)) → b = a.oodBlock m0.dmem :=
  fun h => absurd h List.not_mem_nil

/-- **`malloc`**: the null pointer, or a new block. -/
theorem malloc_call {Sg : Nat} {Stp : MachineState → Prop} (hmal : MallocSpec rt Sg) (hStp : Names m0 k Stp) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0)
    (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i)) (hi : B.i = i) {σ : List (Nat × Sym)} {x : Nat}
    {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ [(.rax, x)] [] A B p Sy lim [] [] = true)
    (hck : callCk A B σ [(.rax, x)] [] Sy lim [] = true) (hH : HeapAt rt S σ0 m0 old new txt st1.data)
    (hb : BornIn A g new) (hn : 0 < (reg st1.data .rdi).toNat)
    (hB : ∀ d2, (reg d2 .rax = 0 ∧ NullAt m0 k i d2 ∧ HeapAt rt S σ0 m0 old new txt d2 ∨
        reg d2 .rax ≠ 0 ∧ MallocAligned (reg st1.data .rdi).toNat (reg d2 .rax) ∧
          HeapAt rt S σ0 m0 old ((reg d2 .rax, (reg st1.data .rdi).toNat) :: new) txt d2) →
      Fresh2 m0 d2 (Out a m0) B (gC σ [(.rax, x)] [] (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [(.rax, x)] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ [(.rax, x)] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ [(.rax, x)] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtC a m0 k B P' (gC σ [(.rax, x)] [] (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  obtain ⟨⟨τ, h⟩, hdf, hpw⟩ := hH
  have hd := call_rsp hA hm hck
  by_cases hr0 : Reaches ⟨m0, Host.addrOf k⟩ st1
  swap
  · exact .done _ (.inr (hStp.lost _ hr0))
  have he : st1 = ⟨st1.data, Kraken.Labels.label! "malloc"⟩ := by rw [← hpc.1]
  rw [he] at hr0
  refine call_step hE (by omega) hA hm hpc (spec_or (spec_reach (s0 := ⟨m0, Host.addrOf k⟩) (hmal τ)))
    (Rc := fun q => τ.own q ∨ scratch st1.data Sg q ∨ False ∨ (st1.data.dmem.get? q).isNone)
    ⟨⟨callee_rtPre hE ho hSg h hd, hn, ProverAsm.Runtime.CallRule.of_sub hE.align (call_rsp hA hm hck) (by decide) hdf⟩, hr0⟩ hi hok hck fun d2 ⟨⟨⟨τ', hal⟩, hdf'⟩, hrsp, hr1, hr2⟩ => ?_
  refine ⟨callEff hE ho hSg ho h hd (Gx := fun _ => False) hal.1 (fun _ hq => hq.elim) (fun _ hq => hq.elim)
    (fun _ hq => hq) (regs_ok hA hb (fun _ hx => hx) fun _ _ _ _ hq => hq), (fun c hc => by cases hc), hB d2 ?_⟩
  rcases h.malloc (stOk hE ho) hn hal fun q hq => callee_st hE hSg hd (scratch_ret hq) with ⟨h1, h2⟩ | ⟨h1, h2, h3, -⟩
  · exact .inl ⟨h1, ⟨⟨st1.data, Kraken.Labels.label! "malloc"⟩, ⟨hr1, rfl, hpc.2⟩, by rw [← hpc.2]; exact hr2, hrsp, h1⟩, ⟨_, h2⟩, hdf', hpw⟩
  · have hpw' : τ'.live.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := hal.1.2.2.1.2.1
    obtain ⟨-, -, -, hl⟩ := hal.2.1.resolve_left fun h => h1 h.1
    rw [hl] at hpw'
    exact .inr ⟨h1, h2, ⟨_, h3⟩, hdf', List.pairwise_cons.mpr
      ⟨fun y hy => (List.pairwise_cons.mp hpw').1 y (h.mem_live hy), hpw⟩⟩

/-- **`free`** of a block `b`: one that the call holds, or the old point's. -/
theorem free_call {Sg : Nat} (hfree : FreeSpec rt Sg) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0)
    (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i)) (hi : B.i = i) {σ : List (Nat × Sym)}
    {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ [] [] A B p Sy lim [] [] = true)
    (hck : callCk A B σ [] [] Sy lim [] = true) (hH : HeapAt rt S σ0 m0 old new txt st1.data)
    {b : BitVec 64 × Nat} (hrdi : reg st1.data .rdi = b.1) {old' : List (BitVec 64 × Nat)}
    (hcase : (b ∈ new ∧ old' = old ∧ ∀ x, x ∈ new' ↔ x ∈ new ∧ x ≠ b) ∨
      (b = a.oodBlock m0.dmem ∧ b ∉ old ∧ old' = b :: old ∧ new' = new))
    (hsl : List.Sublist new' new) (hb : BornIn A g new') (ht : ∀ t ∈ txt', t ∈ txt ∧ ∃ x ∈ new', TxtIn t x) {Stp :
        MachineState → Prop}
    (hB : ∀ d2, HeapAt rt S σ0 m0 old' new' txt' d2 →
      Fresh2 m0 d2 (Out a m0) B (gC σ [] [] (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtC a m0 k B P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  obtain ⟨⟨τ, h⟩, hdf, hpw⟩ := hH
  have hd := call_rsp hA hm hck
  have hrt := callee_rtPre hE ho hSg h hd
  have hlv : b ∈ τ.live := by
    rcases hcase with ⟨h1, -⟩ | ⟨rfl, h2, -⟩
    · exact h.mem_live h1
    · exact (h.live _).mpr (.inl ⟨hE.ood, h2⟩)
  have hbase : ∀ q, InRange b.1 b.2 q → HeapBase σ0 m0 old' q := fun q hq => by
    rcases hcase with ⟨h1, rfl, -⟩ | ⟨-, -, rfl, -⟩
    · exact h.base b h1 q hq
    · exact .inr (.inr ⟨b, List.mem_cons_self, hq⟩)
  have ho' : ∀ x ∈ old', x = a.oodBlock m0.dmem := by
    rcases hcase with ⟨-, rfl, -⟩ | ⟨hb', -, rfl, -⟩
    · exact ho
    · exact fun x hx => (List.mem_cons.mp hx).elim (fun h => h.trans hb') (ho x)
  have hne : ∀ x ∈ new', x ∈ new ∧ x ≠ b := by
    rcases hcase with ⟨-, -, h3⟩ | ⟨hb', h2, -, rfl⟩
    · exact fun x hx => (h3 x).mp hx
    · exact fun x hx => ⟨hx, fun he => h.fresh x hx (he ▸ ⟨hb' ▸ hE.ood, h2⟩)⟩
  have h0 : b.1 ≠ 0 := (hrt.2.2.1.2.2 b hlv).2.2.1
  refine call_step hE (by omega) hA hm hpc (spec_or (hfree τ b.2))
    (Rc := fun q => τ.own q ∨ scratch st1.data Sg q ∨ InRange b.1 b.2 q ∨ (st1.data.dmem.get? q).isNone)
    ⟨freePre_live hrt (by show (reg st1.data .rdi, b.2) ∈ _; rw [hrdi]; exact hlv) fun j hj hq => ?_,
      ProverAsm.Runtime.CallRule.of_sub hE.align (call_rsp hA hm hck) (by decide) hdf⟩ hi hok hck
    fun d2 ⟨⟨τ', hr, _⟩, hdf'⟩ => ?_
  · refine ((stOk hE ho') _ (callee_st hE hSg hd hq)).1 (hbase _ ?_)
    rw [show st1.data.regs.get64 .rdi = b.1 from hrdi]
    exact inRange_lt hj
  · rw [hrdi] at hr
    obtain ⟨-, hp, hl⟩ := hr.resolve_left fun h => h0 h.1
    refine ⟨callEff hE ho hSg ho' h hd (Gx := InRange b.1 b.2) hp (fun _ hq => .inr hq) hbase (fun _ hq => hq)
      (regs_ok hA hb (fun x hx => (hne x hx).1) fun x hx q hq =>
        h.off_block (h.mem_live (hne x hx).1) hlv (hne x hx).2 hq), (fun c hc => by cases hc), hB d2 ⟨⟨τ', ?_⟩, hdf',
            hpw.sublist hsl⟩⟩
    have hscr : ∀ q, scratch st1.data Sg q → scratchRet m0 S q := fun q hq => callee_st hE hSg hd (scratch_ret hq)
    rcases hcase with ⟨h1, rfl, h3⟩ | ⟨hb', h2, rfl, rfl⟩
    · exact h.free (stOk hE ho) h1 hp hl hscr h3 ht
    · have := h.take (stOk hE ho) (hb' ▸ hE.ood) h2 hp hl hscr
      exact { this with txt := fun t ht' => this.txt t (ht t ht').1 }

/-- **`memcpy`** of `n` bytes at `s` into the whole block at RDI: `s` lies off what the runtime may change and off the
stack. -/
theorem memcpy_call {Sg : Nat} (hcpy : MemcpySpec rt Sg) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0)
    (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i) {σ : List (Nat × Sym)}
    {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ [] [] A B p Sy lim [] [] = true)
    (hck : callCk A B σ [] [] Sy lim [] = true) (hH : HeapAt rt S σ0 m0 old new txt st1.data)
    {s : BitVec 64} {n : Nat} (hdst : (reg st1.data .rdi, n) ∈ new) (hrsi : reg st1.data .rsi = s)
    (hrdx : (reg st1.data .rdx).toNat = n) (hsm : Mapped m0.dmem s n) (hsw : NoWrap s n)
    (hsb : ∀ i < n, ¬HeapBase σ0 m0 old (s + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (s + BitVec.ofNat 64 i))
    (hsub : ∀ x ∈ new', x ∈ new ∧ x ≠ (reg st1.data .rdi, n)) (hb : BornIn A g new')
    (ht : ∀ t ∈ txt, ∃ x ∈ new', TxtIn t x) {Stp : MachineState → Prop}
    (hB : ∀ d2, HeapAt rt S σ0 m0 old new ((reg st1.data .rdi, NativeRustcX64.bytesOf m0.dmem s n) :: txt) d2 →
      Fresh2 m0 d2 (Out a m0) B (gC σ [] [] (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtC a m0 k B P' (gC σ [] [] (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  obtain ⟨⟨τ, h⟩, hdf, hpw⟩ := hH
  have hd := call_rsp hA hm hck
  have hrt := callee_rtPre hE ho hSg h hd
  have hS : 336 ≤ S := by omega
  have hst := stk hE
  have hlen : (NativeRustcX64.bytesOf m0.dmem s n).length = n := by simp [NativeRustcX64.bytesOf]
  obtain ⟨hdm, hdw, -, -, hn0, -⟩ := hrt.2.2.1.2.2 _ (h.mem_live hdst)
  simp only at hdm hdw hn0
  have hsame : ∀ i < n, st1.data.dmem.get? (s + BitVec.ofNat 64 i) = m0.dmem.get? (s + BitVec.ofNat 64 i) :=
    fun i hi => h.mem (hsb i hi).1 (hsb i hi).2
  have hscr : ∀ q, scratch st1.data Sg q → scratchRet m0 S q := fun q hq => callee_st hE hSg hd (scratch_ret hq)
  have hbytes : NativeRustcX64.bytesOf st1.data.dmem s n = NativeRustcX64.bytesOf m0.dmem s n :=
    List.map_congr_left fun i hi => by rw [hsame i (List.mem_range.mp hi)]
  have hoff : ∀ i < n, ¬scratchRet st1.data Sg (reg st1.data .rdi + BitVec.ofNat 64 i) := fun i hi hq =>
    h.st_off (stOk hE ho) hdst (inRange_lt hi) (callee_st hE hSg hd hq)
  have hr8 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 336 := hd
  -- the destination is a live block and the callee's stack is the caller's: the runtime owns neither
  have hrule : DataRule rt (CopyMem Sg st1.data) st1.data :=
    ProverAsm.Runtime.DataRule.of_inv (ProverAsm.Runtime.CallRule.of_sub hE.align hd (by decide) hdf) hrt.2.1 fun q hq => hq.elim
      (fun hq => by
        rw [hrdx] at hq
        have e : q = reg st1.data .rdi + BitVec.ofNat 64 (q - reg st1.data .rdi).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [e]
        exact hrt.2.2.1.1 _ (h.mem_live hdst) _ hq)
      fun hq => hrt.2.2.2.1 q hq
  refine call_step hE hS hA hm hpc (spec_or hcpy)
    (Rc := fun q => scratch st1.data Sg q ∨ InRange (reg st1.data .rdi) n q)
    ⟨⟨⟨Nat.zero_le _, hrt.1.2.1, fun j hj => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrt.1, hrule⟩ hi hok hck
    fun d2 ⟨⟨⟨d, ⟨_, hby, hso, hsv⟩, hsc⟩, hk⟩, hdf'⟩ => ?_
  · have hj' : j < 8 := by omega
    have := hrt.1.2.2 (Sg + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel,
      show rspOf st1.data = rspOf st1.data - BitVec.ofNat 64 0 by simp] at this
  · rw [hrdx]; exact hdm
  · rw [hrdx, hrsi]; exact fun i hi => by rw [hsame i hi]; exact hsm i hi
  · rw [hrdx]; exact hdw
  · rw [hrdx, hrsi]; exact hsw
  · rw [hrdx, hrsi]
    exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := HeapBase σ0 m0 old) hn0 hn0
      (fun i hi => h.base _ hdst _ (inRange_lt hi)) fun i hi => (hsb i hi).1
  · rw [hrdx]
    refine ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := HeapBase σ0 m0 old) hn0 (by decide)
      (fun i hi => h.base _ hdst _ (inRange_lt hi)) fun i hi => ((stOk hE ho) _ ?_).1
    rw [scr_iff hE, hd, toNat_add_ofNat _ _ (by rw [rsp_sub hE hS]; omega), rsp_sub hE hS]
    omega
  · rw [hrdx, hrsi, hbytes] at hby
    rw [hrdx] at hso
    have hW : SameOutside st1.data.dmem d2.dmem fun q => scratch st1.data Sg q ∨ InRange (reg st1.data .rdi) n q :=
      fun q hq => (hsc q fun h' => hq (.inl h')).trans (hso q fun h' => hq (.inr h'))
    refine ⟨⟨hW.mono fun q hq => .inr (.inl hq), fun q hq => .inl ?_, fun r b' n' hr j hj hq => ?_, Kept.toRel hk,
        hsv.1⟩,
      (fun c hc => by cases hc), hB d2 ⟨⟨τ, h.write (stOk hE ho) hW hk (fun q hq => hq.imp (hscr q) fun hq =>
        ⟨_, hdst, hq⟩) fun t ht' => ?_⟩, hdf', hpw⟩⟩
    · rcases hq with hq | hq
      · exact below_out hE hS ((scr_iff hE).mp (hscr q hq)).1 (callee_below hE hSg hd hq)
      · exact base_out hE hS ho (h.base _ hdst q hq)
    · rcases regs_ok (Gx := InRange (reg st1.data .rdi) n) hA hb (fun x hx => (hsub x hx).1) (fun x hx q hq =>
        h.off_block (h.mem_live (hsub x hx).1) (h.mem_live hdst) (hsub x hx).2 hq) r b' n' hr j hj with h1 | ⟨x, hx, h1,
            h2⟩
      · rcases hq with hq | hq
        · exact below_out hE hS ((scr_iff hE).mp (hscr _ hq)).1 (callee_below hE hSg hd hq) h1
        · exact base_out hE hS ho (h.base _ hdst _ hq) h1
      · rcases hq with hq | hq
        · exact h.st_off (stOk hE ho) hx h1 (hscr _ hq)
        · exact h2 hq
    · rcases List.mem_cons.mp ht' with rfl | ht'
      · refine .inr ⟨⟨_, hdst, TxtIn.self (reg st1.data .rdi, n) _ (Nat.le_of_eq hlen)⟩, fun j hj => ?_⟩
        rw [hsc _ fun hq => hoff j (by rwa [hlen] at hj) (scratch_ret hq)]
        exact hby j hj
      · obtain ⟨x, hx, hin⟩ := ht t ht'
        refine .inl ⟨ht', fun j hj hq => ?_⟩
        rcases hq with hq | hq
        · exact h.st_off (stOk hE ho) (hsub x hx).1 (hin.byte hj) (hscr _ hq)
        · exact h.off_block (h.mem_live (hsub x hx).1) (h.mem_live hdst) (hsub x hx).2 (hin.byte hj) hq

/-- **`grow_one`'s contract with the stops `Stp`.** -/
def GrowOnce (Stp : MachineState → Prop) (rt : Runtime) (Sg : Nat) (l : Label) : Prop :=
  ∀ σ h, RunsTo Stp (Kraken.Labels.label! l) (Statement.RawVec.GrowOnePreFor 8 rt Sg σ h)
    (Statement.RawVec.GrowOnePostFor 8 8 rt Sg σ h)

/-- A refused allocation of `grow_one`, called on a possible run from the entry, is one of the stops. -/
theorem grow_named {Stp : MachineState → Prop} {Sg : Nat} {l : Label} (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg l) (hStp : Names m0 k Stp) (hl : l = growLabel) (σ : RtState) (h : VecHdr) :
    RunsTo Stp (Kraken.Labels.label! l) (fun m => Statement.RawVec.GrowOnePreFor 8 rt Sg σ h m ∧ Reaches ⟨m0, Host.addrOf k⟩ ⟨m, Kraken.Labels.label! l⟩) (Statement.RawVec.GrowOnePostFor 8 8 rt Sg σ h) :=
  fun m ⟨hm, hr⟩ => (eventually_reaches (hgrow σ h m hm)).mono fun _ ⟨h1, h2⟩ => h1.imp_right fun h3 => hStp.grow _ _ hr (by rw [hl]) h2 h3

/-- **`grow_one`** on a `Vec` header in the frame, at `o`, its block `(v, 8 * c)`: a new block with the old bytes. -/
theorem grow_call {Stp : MachineState → Prop} {Sg : Nat} {l : Label} (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg l) (hStp : Names m0 k Stp) (hl : l = growLabel)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (ho : ∀ b ∈ old, b = a.oodBlock m0.dmem) (hA : AtC a m0 k A P g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat} {lim clim cp : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim cp = true) (hck : callCk A B σ res resM Sy lim clim = true)
    (hH : HeapAt rt S σ0 m0 old new txt st1.data) {o c : Nat} {v : BitVec 64} (ho1 : 8 ≤ o) (ho2 : o + 16 ≤ 336)
    (hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 336 + BitVec.ofNat 64 o)
    (hcl : ∀ q, InRange (reg st1.data .rdi) 16 q → InLim (A.envAt k g st.data) clim q) (hc : 0 < c)
    (hc' : c < 2 ^ 64) (hraw : Statement.RawVec.RawVecAt st1.data.dmem (reg st1.data .rdi) ⟨BitVec.ofNat 64 c, v⟩)
    (hv : (v, 8 * c) ∈ new) (hnew : ∀ x, x ∈ new' ↔ x ∈ new ∧ x ≠ (v, 8 * c))
    (hsl : List.Sublist new' new) (hb : BornIn A g new')
    (ht : ∀ t ∈ txt, ∃ x ∈ new', TxtIn t x)
    (hB : ∀ d2 w, word d2.dmem (reg st1.data .rdi) = BitVec.ofNat 64 (max (2 * c) 4) →
      word d2.dmem (reg st1.data .rdi + 8#64) = w → w.toNat % 8 = 0 →
      (∀ j < 8 * c, d2.dmem.get? (w + BitVec.ofNat 64 j) = st1.data.dmem.get? (v + BitVec.ofNat 64 j)) →
      HeapAt rt S σ0 m0 old ((w, 8 * max (2 * c) 4) :: new') txt d2 →
      (∀ c ∈ cp, ∀ j < c.2.2, d2.dmem.get? ((B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2).base c.1 +
          BitVec.ofNat 64 j) = st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 d2 (Out a m0) B (gC σ res resM (A.envAt k g st.data) d2) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ res resM (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      AtC a m0 k B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  obtain ⟨⟨τ, h⟩, hdf, hpw⟩ := hH
  have hd := call_rsp hA hm hck
  by_cases hr0 : Reaches ⟨m0, Host.addrOf k⟩ st1
  swap
  · exact .done _ (.inr (hStp.lost _ hr0))
  have he : st1 = ⟨st1.data, Kraken.Labels.label! l⟩ := by rw [← hpc.1]
  rw [he] at hr0
  have hrt := callee_rtPre hE ho hSg h hd
  have hS : 336 ≤ S := by omega
  have hst := stk hE
  have hS0 := rsp_sub hE hS
  have hcn : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc']
  have hblk : VecHdr.block ⟨BitVec.ofNat 64 c, v⟩ 8 = [(v, 8 * c)] := by
    unfold VecHdr.block
    rw [ite_eq_right (fun he => by
      have := congrArg BitVec.toNat he
      rw [hcn] at this
      simp at this
      omega), hcn]
  obtain ⟨hvm, hvw, -, hv63, -, -⟩ := hrt.2.2.1.2.2 _ (h.mem_live hv)
  simp only at hvm hvw hv63
  have hrdiN : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 336 + o := by
    rw [hrdi, toNat_add_ofNat _ _ (by omega), hS0]
  have hhdr : ∀ q, InRange (reg st1.data .rdi) 16 q → scratchRet m0 S q := fun q hq => by
    rw [inRange_iff (by omega), hrdiN] at hq
    exact (scr_iff hE).mpr (by omega)
  have hsN : (rspOf st1.data - BitVec.ofNat 64 Sg).toNat = (rspOf m0).toNat - 336 - Sg := by
    rw [hd, sub_nat (by omega), hS0]
  have hscr : ∀ q, scratch st1.data Sg q → scratchRet m0 S q := fun q hq => callee_st hE hSg hd (scratch_ret hq)
  have hblkB : ∀ j < 8 * c, HeapBase σ0 m0 old (v + BitVec.ofNat 64 j) := fun j hj => h.base _ hv _ (inRange_lt hj)
  have hstS := stOk hE ho
  refine call_step hE hS hA hm hpc (grow_named hgrow hStp hl τ ⟨BitVec.ofNat 64 c, v⟩)
    ⟨⟨ProverAsm.Runtime.CallRule.of_sub hE.align (call_rsp hA hm hck) (by decide) hdf, hrt, hraw, by show 8 * (BitVec.ofNat 64 c).toNat < _; rw [hcn]; exact hv63, ?_, ⟨?_, ?_⟩, ?_, ?_⟩, hr0⟩ hi hok hck
    (Rc := fun q => τ.own q ∨ scratch st1.data Sg q ∨ InRange v (8 * c) q ∨ (st1.data.dmem.get? q).isNone)
    fun d2 hq => ?_
  · rw [hblk]
    exact fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨h.mem_live hv, hvm, hvw⟩
  · rw [hblk]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · show (reg st1.data .rdi).toNat + 16 ≤ 2 ^ 64; omega
    · show (rspOf st1.data - BitVec.ofNat 64 Sg).toNat + (Sg + 8) ≤ _; rw [hsN]; omega
    · exact hvw
  · rw [hblk]
    refine List.Pairwise.cons (fun y hy => ?_) (List.Pairwise.cons (fun y hy => ?_) (List.pairwise_singleton _ _))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · show (reg st1.data .rdi).toNat + 16 ≤ (rspOf st1.data - BitVec.ofNat 64 Sg).toNat ∨
          (rspOf st1.data - BitVec.ofNat 64 Sg).toNat + (Sg + 8) ≤ (reg st1.data .rdi).toNat
        rw [hsN, hrdiN]
        omega
      · exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := fun q => ¬HeapBase σ0 m0 old q) (Nat.succ_pos 15)
          (by simp only; omega) (fun j hj => (hstS _ (hhdr _ (inRange_lt hj))).1) fun j hj hn => hn (hblkB j hj)
    · rw [List.mem_singleton.mp hy]
      exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := fun q => ¬HeapBase σ0 m0 old q) (by simp [stackRegion])
        (by simp only; omega) (fun j hj => (hstS _ (callee_st hE hSg hd (inRange_lt hj))).1) fun j hj hn => hn (hblkB j
            hj)
  · rintro q ⟨r, hr, hin⟩ hw
    rw [List.mem_singleton.mp hr] at hin
    exact (hstS q (hhdr q hin)).1 (h.own q hw)
  · exact fun l hl j hj hin => (hstS _ (hhdr _ hin)).2 l hl j hj rfl
  · obtain ⟨τ', h', hp, hraw', hcap, -, hal, hbl, hby, hlive, hmv, hno, -, -, hdf'⟩ := hq
    rw [hblk] at hp hlive hmv
    simp only [hcn] at hcap hby
    have hcap' : h'.cap.toNat = max (2 * c) 4 := hcap
    have hblk' : h'.block 8 = [(h'.ptr, 8 * max (2 * c) 4)] := by
      unfold VecHdr.block
      rw [ite_eq_right (fun he => by rw [he] at hcap'; simp at hcap'; omega), hcap']
    rw [hblk'] at hbl hlive hmv
    have hreg1 : ∀ q, InRegions [(v, 8 * c)] q ↔ InRange v (8 * c) q := fun q =>
      ⟨fun ⟨r, hr, hq⟩ => by
          rw [List.mem_singleton.mp hr] at hq; exact hq, fun hq => ⟨_, List.mem_singleton_self _, hq⟩⟩
    have hp' : RtPostRel rt Sg τ τ' (fun q => InRange (reg st1.data .rdi) 16 q ∨ InRange v (8 * c) q)
        (InRange v (8 * c)) st1.data d2 := by
      have e1 : (fun q => InRange (reg st1.data .rdi) 16 q ∨ InRegions [(v, 8 * c)] q) =
          fun q => InRange (reg st1.data .rdi) 16 q ∨ InRange v (8 * c) q := funext fun q => propext (or_congr Iff.rfl
              (hreg1 q))
      have e2 : InRegions [(v, 8 * c)] = InRange v (8 * c) := funext fun q => propext (hreg1 q)
      rw [← e1, ← e2]
      exact hp
    have hbyte : ∀ q, InRange h'.ptr (8 * max (2 * c) 4) q → HeapBase σ0 m0 old q := fun q hq => by
      rcases hmv with he | hh
      · have := List.cons.inj he
        rw [Prod.mk.injEq] at this
        rw [this.1.1, this.1.2] at hq
        exact h.base _ hv q hq
      · obtain ⟨j, hj, rfl⟩ := exists_off (b := (h'.ptr, 8 * max (2 * c) 4)) hq
        rcases ((hh _ (List.mem_singleton_self _)).2.2 j hj).1 with h1 | h1 | h1
        · exact h.own _ h1
        · exact h.none h1
        · exact h.base _ hv _ ((hreg1 _).mp h1)
    have hHeap : Heap rt σ0 m0 (scratchRet m0 S) old ((h'.ptr, 8 * max (2 * c) 4) :: new') txt τ' d2 := by
      refine h.call hp' (fun _ hb => hb) hscr (fun q hq => hq.symm.imp (h.base _ hv q) (hhdr q)) (h.base _ hv)
        (fun q hq hw => ?_) (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) fun t ht' => ?_
      · rcases hq with hq | hq
        · exact absurd hw (hno q ⟨_, List.mem_singleton_self _, hq⟩)
        · exact h.base _ hv q hq
      · rw [hlive, List.foldl_cons, List.foldl_nil, List.cons_append, List.nil_append, List.mem_cons, List.mem_cons,
          mem_live_erase h.rtAt.2.1 (h.mem_live hv), h.live x, hnew]
        have hf := h.fresh _ hv
        constructor
        · rintro (h1 | ⟨h1 | h1, h2⟩)
          · exact .inr (.inl h1)
          · exact .inl h1
          · exact .inr (.inr ⟨h1, h2⟩)
        · rintro (h1 | h1 | h1)
          · exact .inr ⟨.inl h1, fun he => hf (he ▸ h1)⟩
          · exact .inl h1
          · exact .inr ⟨.inr h1.1, h1.2⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hbyte
        · exact h.base x ((hnew x).mp hx).1
      · rcases List.mem_cons.mp hx with rfl | hx
        · intro hc0
          rcases hmv with he | hh
          · exact h.fresh _ hv ((List.cons.inj he).1 ▸ hc0)
          · have hlv := (h.live _).mpr (.inl hc0)
            have h8 : 0 < 8 * max (2 * c) 4 := by omega
            rcases ((hh _ (List.mem_singleton_self _)).2.2 0 h8).1 with h1 | h1 | h1
            · exact h.rtAt.2.1.1 _ hlv 0 h8 h1
            · exact not_none_of_some ((h.rtAt.2.1.2.2 _ hlv).1 0 h8) h1
            · by_cases he : ((h'.ptr, 8 * max (2 * c) 4) : BitVec 64 × Nat) = (v, 8 * c)
              · exact h.fresh _ hv (he ▸ hc0)
              · exact h.off_block hlv (h.mem_live hv) he (inRange_lt h8) ((hreg1 _).mp h1)
        · exact h.fresh x ((hnew x).mp hx).1
      · obtain ⟨x, hx, hin⟩ := ht t ht'
        have hx' := (hnew x).mp hx
        refine ⟨⟨x, List.mem_cons_of_mem _ hx, hin⟩, .inl ⟨ht', fun j hj => ⟨fun hs =>
          h.st_off hstS hx'.1 (hin.byte hj) (hscr _ hs), fun hs => hs.elim (fun hs =>
            h.st_off hstS hx'.1 (hin.byte hj) (hhdr _ hs)) (h.off_block (h.mem_live hx'.1) (h.mem_live hv) hx'.2
              (hin.byte hj))⟩⟩⟩
    refine ⟨callEff hE ho hSg ho h hd (Gx := InRange v (8 * c)) hp' (fun q hq => hq.imp (hcl q) id) (h.base _ hv)
      (fun _ hq => hq) (regs_ok hA hb (fun x hx => ((hnew x).mp hx).1) fun x hx q hq =>
        h.off_block (h.mem_live ((hnew x).mp hx).1) (h.mem_live hv) ((hnew x).mp hx).2 hq),
      hB d2 h'.ptr ?_ ?_ hal (fun j hj => ?_) ⟨⟨τ', hHeap⟩, hdf', List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw.sublist
          hsl⟩⟩⟩
    · rw [word_of_usizeAt (usizeAt_of_wordAt hraw'.1 (BitVec.isLt _)), hcap']
    · rw [word_of_usizeAt (usizeAt_of_wordAt hraw'.2 (BitVec.isLt _)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have hl : (NativeRustcX64.bytesOf st1.data.dmem v (8 * c)).length = 8 * c := by simp [NativeRustcX64.bytesOf]
      rw [hby j (by rw [hl]; exact hj)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hvm j hj)
      rw [hy]
      rfl
    · have hpw' : τ'.live.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := hp'.2.2.1.2.1
      rw [hlive] at hpw'
      have hy' := (hnew y).mp hy
      exact (List.pairwise_cons.mp hpw').1 y ((mem_live_erase h.rtAt.2.1 (h.mem_live hv)).mpr ⟨h.mem_live hy'.1, hy'.2⟩)

/-! ## New regions -/

/-- **A block, or a part of one, as the last region of a cut**: apart from the code's own regions and from the other
born ones. -/
theorem fresh_last {p : Nat} (hB : B.rs.length = p + 1) (hbp : p ∈ B.born) {d : MachineData} {b : BitVec 64} {n : Nat}
    (hr : (B.regions g')[p]? = some (b, n)) (hn : 0 < n) (hmap : Mapped d.dmem b n) (hnw : NoWrap b n)
    (hout : ∀ i < n, Out a m0 (b + BitVec.ofNat 64 i))
    (hoth : ∀ r < p, ∀ b2 n2, (B.regions g')[r]? = some (b2, n2) →
      (0 < n2 ∧ ∀ i < n2, InRegions (mineRs a m0) (b2 + BitVec.ofNat 64 i)) ∨ Apart b n b2 n2) :
    Fresh2 m0 d (Out a m0) B g' p :=
  fresh2_new hB hbp hr hmap hnw (fun r2 b2 n2 hne hr2 _ => by
    have hlt := regions_lt hr2
    exact (hoth r2 (by omega) b2 n2 hr2).elim (fun ⟨h0, h⟩ =>
      ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Out a m0) hn h0 hout fun i hi h' => h' (h i hi)) id)
    fun i hi => .inl (hout i hi)

/-- The first six regions of a cut are the code's own, as the earlier cut's. -/
theorem low_mine (hA : AtC a m0 k A P g st) (hcA : cutOk A = true) (hcB : cutOk B = true) (hg : ∀ j < 21, g' j = g j)
    {r : Nat} (hr : r < 6) {b : BitVec 64} {n : Nat} (hb : (B.regions g')[r]? = some (b, n)) :
    0 < n ∧ (A.regions g)[r]? = some (b, n) ∧ ∀ i < n, InRegions (mineRs a m0) (b + BitVec.ofNat 64 i) := by
  have hAr : (A.regions g)[r]? = some (b, n) := by
    rw [Cut.regions_get, rs_low (cutOk_spec hcB).1 hr] at hb
    rw [Cut.regions_get, rs_low (cutOk_spec hcA).1 hr]
    interval_cases r <;> simp only [baseRs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some] at hb ⊢
        <;>
      rw [← hb, hg _ (by decide)]
  refine ⟨?_, hAr, fun i hi => Classical.not_not.mp (hA.outer r b n hAr ((cutOk_spec hcA).2.2.2.2 r hr) i hi)⟩
  rw [Cut.regions_get, rs_low (cutOk_spec hcA).1 hr] at hAr
  interval_cases r <;> simp only [baseRs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hAr <;> omega

end

end

end ProverAsm.Whir.X64.PcsOpen
