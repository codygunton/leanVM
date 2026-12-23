module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Entry
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Model

/-!
# `leaf::add_term`: what the cuts' steps share

- the cuts' regions (`regs4`): the frame, the `Vec`, the term and region 3;
- `same0_leaf`: only the frame written, across a leaf that writes in the frame;
- `rtIn_write`: the runtime across writes to the stack, the `Vec` or a live block;
- `elt_at`, `elt_loads`: the terms at a cut before the buffer is written, and the words a load reads;
- `elt_fresh`: an element of the entry's buffer as a new region 3;
- `exit_post`: the runtime's part of the return, from a `ret` leaf whose writes are the frame's, the
  `Vec`'s or a born region's.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## Words -/

/-- A `usize` below `2^32` is the word of its low four bytes. -/
theorem load4_usize [Kraken.Labels] {env : Env} {r v : Nat} (hu : UsizeAt env.mem0 (env.base r) v)
    (hv : v < 256 ^ 4) : env.load r 0 4 = BitVec.ofNat 64 v :=
  load_of_wordAt (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordAt_of_digits hv fun i hi => by
      rw [ProverAsm.Bus.X64.bytes_of_usizeAt hu i (by omega)]
      simp only [Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1, Nat.pow_mul])

/-- A term's tag word. -/
theorem TermAt.tag {d : DataMem} {a : BitVec 64} {u : Term} (h : TermAt d a u) : UsizeAt d a (tagOf u.1) := by
  rcases u with ⟨s, c⟩
  cases s with
  | col i => exact h.1.1
  | prod i j => exact h.1.1
  | index => exact h.1

/-- A term's coefficient's limb `l`. -/
theorem TermAt.limb {d : DataMem} {a : BitVec 64} {u : Term} (h : TermAt d a u) {l : Nat} (hl : l < 3) :
    UsizeAt d (a + BitVec.ofNat 64 (24 + 8 * l)) (limbW u.2 l).toNat := by
  have := eBytes_usize h.2 hl
  rwa [off, addr_add] at this

/-! ## The cuts' regions -/

/-- The four regions of a cut with the frame, the `Vec`, the term and region 3 at ghost `x`. -/
theorem regs4 [Host] {k : Nat} {c : Cut2} {x : Nat} (hrs : c.rs = baseRs ++ [(x, 48)]) (g : Nat → BitVec 64)
    (d : MachineData) : (c.envAt k g d).regions = [(g 17, 40), (g 5, 24), (g 4, 48), (g x, 48)] := by
  show c.rs.map (fun p => (g p.1, p.2)) = _
  rw [hrs]; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-! ## Memory before the buffer is written -/

/-- **Only the frame written**, across a leaf whose writes are in the frame. -/
theorem same0_leaf (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtA k m0 σ0 S tp cap c P g st) (hrs : c.rs[0]? = some (17, 40))
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 32)) = true)
    (h0 : Same0 m0 st.data) : Same0 m0 st'.data := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  have hso := hm.sameOutside_within hA.wf hw
  refine fun a ha => (hso a fun h => ha ?_).trans (h0 a ha)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hq0, hqs⟩ := hl q hq
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [hq0, Cut.regions_get, hrs] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  omega

/-- A buffer byte is not a frame byte. -/
theorem buf_not_frame (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {i : Nat} (hi : i < 48 * cap) :
    ¬InRange (rspOf m0 - BitVec.ofNat 64 32) 40 (tp + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨-, -, ⟨⟨hnw, hap⟩, -, -⟩, -, -, -⟩ := pre_regions hpre
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [toNat_sub_ofNat hS0] at hap
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The terms before the buffer is written**: as at the entry. -/
theorem elt_at (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {d : MachineData} (h0 : Same0 m0 d)
    {j : Nat} (hj : j < ts.size) : TermAt d.dmem (off tp (48 * j)) ts[j] := by
  have hle := (pre_vec hpre).2.2.2.1
  refine TermAt.move (pre_elt hpre hj) fun i hi => h0 _ ?_
  rw [off, addr_add]
  exact buf_not_frame hS hpre (by omega)

/-- The `Vec`'s words before the buffer is written: as at the entry. -/
theorem vec_at (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {d : MachineData} (h0 : Same0 m0 d)
    {o v : Nat} (hu : UsizeAt m0.dmem (off (reg m0 .rdi) o) v) (ho : o + 8 ≤ 24) :
    UsizeAt d.dmem (off (reg m0 .rdi) o) v := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨⟨⟨hnw, hap⟩, -, -⟩, -⟩ := pre_regions hpre
  refine ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => h0 _ ?_
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [toNat_sub_ofNat hS0] at hap
  rw [off, addr_add, inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## The runtime across writes -/

/-- **The runtime across writes** to the stack, the `Vec` or a block live for it. -/
theorem rtIn_write (hpre : AddTermPre rt S σ0 ts t tp cap m0) {σ : RtState} {d d' : MachineData}
    (h : RtIn rt σ0 m0 (Xb tp cap) σ d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem)
    (hR : ∀ a, R a → scratchRet m0 S a ∨ InRange (reg m0 .rdi) 24 a ∨ ∃ b ∈ σ.live, InRange b.1 b.2 a) :
    RtIn rt σ0 m0 (Xb tp cap) σ d' := by
  have hrt := hpre.2.1
  obtain ⟨⟨hoR, hnR, hgR⟩, -, -, -, -, -⟩ := pre_regions hpre
  obtain ⟨hw0, hw8, hw16, -⟩ := pre_vec hpre
  have hvec : ∀ i < 24, MineF σ0 S m0 (Xb tp cap) (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi =>
    mineF_of_region hrt (mapped24 hw0 hw8 hw16) hoR hnR
      (fun j hj => not_inRange_of_apart (pre_regions hpre).2.2.2.2.1 hoR.1 (pre_regions hpre).2.2.1.1.1 hj) hi
  refine h.frame hs hk (fun a ha ho => ?_) (fun l hl i hi ha => ?_)
  · rcases hR a ha with hs | hv | ⟨b, hb, hin⟩
    · exact h.not_stack hrt (buf_off hpre) hs ho
    · obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hoR.1).mp hv).1 ((inRange_iff hoR.1).mp hv).2
      exact h.not_mine (hvec i hi) ho
    · have hnw : NoWrap b.1 b.2 := (h.2.1.2.2 b hb).2.1
      obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnw).mp hin).1 ((inRange_iff hnw).mp hin).2
      exact h.2.1.1 b hb i hi ho
  · rcases hR _ ha with hs | hv | ⟨b, hb, hin⟩
    · exact hrt.2.2.2.2.2 l hl i hi hs
    · exact hgR l hl i hi hv
    · exact h.2.2.1.2.1 b hb l hl i hi hin

/-- The runtime across a leaf whose writes are in the frame below the return address. -/
theorem rtIn_frame (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} (hA : AtA k m0 σ0 S tp cap c P g st) (hrs : c.rs[0]? = some (17, 40))
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 32)) = true)
    {σ : RtState} (h : RtIn rt σ0 m0 (Xb tp cap) σ st.data) : RtIn rt σ0 m0 (Xb tp cap) σ st'.data :=
  rtIn_write hpre h (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) fun _ ha =>
    .inl (scratch_ret (inLim_scratch hpre.2.1 hS hA hrs hl ha))

/-! ## An element as a region -/

/-- **An element of the entry's buffer, new at an edge** as region 3 of `B`. -/
theorem elt_fresh (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {B : Cut2} {x : Nat}
    (hrs : B.rs = baseRs ++ [(x, 48)]) (hborn : 3 ∈ B.born) {g' : Nat → BitVec 64}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 32) (h5 : g' 5 = reg m0 .rdi) (h4 : g' 4 = reg m0 .rsi)
    {j : Nat} (hj : j < cap) (hx : g' x = tp + BitVec.ofNat 64 (48 * j)) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) :
    Fresh2 m0 d (OutF σ0 S 32 m0 (Xb tp cap)) B g' 3 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨-, hmB, hnwB, -, hend⟩ := pre_buf hpre (by omega)
  obtain ⟨⟨hoR, -, -⟩, ⟨hoS, -, -⟩, ⟨hoB, -, -⟩, -, apRB, apSB⟩ := pre_regions hpre
  have hb : (tp + BitVec.ofNat 64 (48 * j)).toNat = tp.toNat + 48 * j := toNat_add_ofNat _ _ (by omega)
  have hreg : B.regions g' = [(g' 17, 40), (g' 5, 24), (g' 4, 48), (g' x, 48)] := by
    show B.rs.map (fun p => (g' p.1, p.2)) = _
    rw [hrs]; rfl
  intro r hr b n hbr
  have hr3 : r = 3 := by
    have := regions_lt (B := B.toCut) hbr
    have : B.rs.length = 4 := by rw [hrs]; rfl
    omega
  subst hr3
  rw [hreg] at hbr
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbr
  obtain ⟨rfl, rfl⟩ := hbr
  rw [hx]
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd hborn h,
    fun _ i hi => .inl (.inr (.inr ?_))⟩
  · rw [addr_add]; exact hk _ (hmB _ (by omega))
  · unfold OffStack NoWrap Apart at hoR hoS hoB
    unfold Apart at apRB apSB ⊢
    rw [toNat_sub_ofNat hS0] at hoR hoS hoB
    rw [hreg] at hb2
    match r2, hb2 with
    | 0, hb2 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h17, hb, toNat_sub_ofNat (by omega)]; omega
    | 1, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h5, hb]; omega
    | 2, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h4, hb]; omega
    | 3, _ => exact absurd rfl hne
    | r2 + 4, hb2 => simp at hb2
  · unfold Xb
    rw [inRange_iff hnwB, addr_add, toNat_add_ofNat _ _ (by omega)]
    omega

/-! ## The return -/

/-- **The runtime's part of a return**, from a `ret` leaf of a cut whose dirty ranges and the leaf's writes
are in the frame below the return address, in the `Vec` or in a born region. -/
theorem exit_post (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} (hA : AtA k m0 σ0 S tp cap c P g st) (hrs : c.rs.take 2 = [(17, 40), (5, 24)])
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk 32 c.toCut Sy (.var 16) lim = true)
    (hl : (c.dirty ++ lim).all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 32)) ||
      (q.1 == 1 && decide (q.2.2 ≤ 24)) || (c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1))) = true)
    {σ : RtState} (hσ : RtIn rt σ0 m0 (Xb tp cap) σ st'.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      RtPost rt S σ0 σ (fun p ↦ InRange (reg m0 .rdi) 24 p ∨ InRange tp (48 * cap) p) m0 st'.data := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hrs0 : c.rs[0]? = some (17, 40) := by
    have := congrArg (·[0]?) hrs; simpa using this
  have hrs1 : c.rs[1]? = some (5, 24) := by
    have := congrArg (·[1]?) hrs; simpa using this
  have hout : ∀ a, OutF σ0 S 32 m0 (Xb tp cap) a →
      σ0.own a ∨ scratch m0 S a ∨ (InRange (reg m0 .rdi) 24 a ∨ InRange tp (48 * cap) a) := fun a h =>
    (out_scratch hpre.2.1 h).imp id fun h => h.imp id .inr
  refine ⟨e1, e2, ⟨e3, hσ.1, hσ.2.1, fun a ha => e4 a fun h => ha ?_, fun a h => ?_, hσ.2.2.1⟩⟩
  · rcases h with h | h | h | h
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      have hq' := List.all_eq_true.mp hl q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.contains_eq_mem] at hq'
      have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
      rcases hq' with (⟨h0, hhi⟩ | ⟨h0, hhi⟩) | ⟨hborn, hsz⟩
      · rw [h0, Cut.regions_get, hrs0] at hb'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
        refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
        omega
      · rw [h0, Cut.regions_get, hrs1] at hb'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        have hnw := hA.wf.noWrap 1 _ _ (show (c.envAt k g st.data).regions[1]? = some (g 5, 24) from by
          show (c.regions g)[1]? = _; rw [Cut.regions_get, hrs1]; rfl)
        rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi] at h1 h2 hnw
        exact .inr (.inr (.inl (.inl ((inRange_iff hnw).mpr ⟨by omega, by omega⟩))))
      · rw [sizeAt_of (c := c.toCut) (g := g) hb'] at hsz
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
        rcases hA.born q.1 (by simpa using hborn) b sz hb' i hi with h | h
        · rcases hout _ h with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (by rw [h]; rfl)))
    · exact h.elim
    · rcases hout a h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases hσ.2.2.2 a h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
