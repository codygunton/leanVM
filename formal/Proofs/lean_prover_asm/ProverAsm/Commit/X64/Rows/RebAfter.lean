module

public import ProverAsm.Commit.X64.Rows.FreeSite
import ProverAsm.Bus.X64.LayoutOf.Body.Entry
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: from `Rebuild::run`'s end to the places (729 to 756)

`rebuild_after`: the vector of the rows built is on the frame; the blocks of the sub-blocks' rows and of the records are
freed. At 756 the walk starts again, with the runtime's state there: the rows built and the sub-blocks are two of its blocks.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.RowsDisp (runSite RunEnd)

set_option Elab.async false

@[expose] public section

/-- The ghosts after the dispatch: ghost 57 is the address of `free`'s GOT slot. -/
def gF [Kraken.Labels] (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j = 57 then gotAddr "free" else g j

/-- The frame's offsets that `Rebuild::run`'s dispatch keeps. -/
def offRun (i : Nat) : Bool :=
  (runSite.wr ++ runSite.pre).all fun w => decide (i < w.1) || decide (w.1 + w.2 ≤ i)

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start deep maxG nl n : Nat} {σ0 σ σv : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat}
  {ev tb : BitVec 64} {m0 : MachineData} {cap : Nat} {L : List (BitVec 64 × Nat)} {cs : List Coset}
  {g : Nat → BitVec 64} {st1 st : MachineState} {d : DataMem}

/-- **The seven regions, at a later point**, are mapped and the walk's. -/
theorem held7 (hC : Ctx 608 S [] σv { m0 with dmem := d }) {len : Nat}
    (hG : ∀ r ∈ gl ps len m0, NoWrap r.1 r.2 ∧ ∀ i < r.2, Mine [] σv S { m0 with dmem := d } (off r.1 i))
    {c : Cut2} (hr : ∀ i < 7, (c.regions g)[i]? = [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24),
      (reg m0 .rsi, 48), (reg m0 .rdx, 72), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (off (rspOf m0) 8, 8)][i]?) :
    ∀ r < 7, ∀ b z, (c.regions g)[r]? = some (b, z) → ∀ i < z, (d.get? (off b i)).isSome ∧
      ¬Out 608 [] σv S { m0 with dmem := d } (off b i) := fun r h7 b z hb i hi => by
  rw [hr r h7] at hb
  have key : ∀ x ∈ gl ps len m0, ∀ i < x.2, (d.get? (off x.1 i)).isSome ∧
      ¬Out 608 [] σv S { m0 with dmem := d } (off x.1 i) := fun x hx i hi =>
    ⟨((hG x hx).2 i hi).1, ((hG x hx).2 i hi).not_out hC⟩
  have mO : ∀ {x}, x ∈ objs ps len (reg m0 .rcx) m0 → x ∈ gl ps len m0 := fun h => List.mem_append_left _ h
  have mG : ∀ {x}, x ∈ [(off (rspOf m0) 8, 8), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (gotAddr "free", 8)] →
    x ∈ gl ps len m0 := fun h => List.mem_append_right _ h
  match r, h7, hb with
  | 0, _, hb =>
    cases hb
    have h := frame_ok hC (frame_in hC (j := i) hi).1 (frame_in hC (j := i) hi).2
    exact ⟨h.1, h.2.2⟩
  | 1, _, hb => cases hb; exact key _ (mO List.mem_cons_self) i hi
  | 2, _, hb => cases hb; exact key _ (mO (List.mem_cons_of_mem _ List.mem_cons_self)) i hi
  | 3, _, hb => cases hb; exact key _ (mO (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) i hi
  | 4, _, hb => cases hb; exact key _ (mG (List.mem_cons_of_mem _ List.mem_cons_self)) i hi
  | 5, _, hb => cases hb; exact key _ (mG (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) i hi
  | 6, _, hb => cases hb; exact key _ (mG List.mem_cons_self) i hi

/-- **The GOT slot of `free`**, as region 7 of a cut of the frees. -/
theorem slot7 (hC : Ctx 608 S [] σv { m0 with dmem := d }) {len : Nat}
    (hG : ∀ r ∈ gl ps len m0, NoWrap r.1 r.2 ∧ ∀ i < r.2, Mine [] σv S { m0 with dmem := d } (off r.1 i))
    (hres : GotApart (reg m0 .rdi) 24) {B : Cut2} (hrs : B.rs = rs1 ++ [(57, 8)]) (hro : B.ro = [2, 3, 4, 5, 6, 7])
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608) (h5 : g 5 = reg m0 .rdi) (h57 : g 57 = gotAddr "free") :
    ∀ r, 7 ≤ r → ∀ b z, (B.regions g)[r]? = some (b, z) → r ∈ B.ro ∧ NoWrap b z ∧
      (∀ i < z, (d.get? (off b i)).isSome ∧ ¬Out 608 [] σv S { m0 with dmem := d } (off b i)) ∧
      ∀ r' b' z', r' ∉ B.ro → (B.regions g)[r']? = some (b', z') → Apart b' z' b z := fun r h7 b z hb => by
  have hr : B.regions g = (rs1 ++ [(57, 8)]).map fun p : Nat × Nat => (g p.1, p.2) := by
    show B.rs.map _ = _
    rw [hrs]
  have hlt : r < 8 := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [hr] at this
    exact this
  obtain rfl : r = 7 := by omega
  rw [hr] at hb
  have hb : some (g 57, 8) = some (b, z) := hb
  cases hb
  rw [h57, hro]
  have hm := hG (gotAddr "free", 8) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))
  refine ⟨by decide, hm.1, fun i hi => ⟨(hm.2 i hi).1, (hm.2 i hi).not_out hC⟩, fun r' b' z' hro' hb' => ?_⟩
  have hlt' : r' < 8 := by
    have := (List.getElem?_eq_some_iff.mp hb').1
    rw [hr] at this
    exact this
  rw [hr] at hb'
  match r', hlt', hb' with
  | 0, _, hb' =>
    have hb' : some (g 17, 616) = some (b', z') := hb'
    cases hb'
    rw [h17]
    refine apart_of_sep (Q := scratchRet m0 S) (by decide) (by decide) (fun i hi => ?_) fun i hi => (hm.2 i hi).2.2.1
    have := frame_in hC (j := i) hi
    exact frame_stack hC this.1 this.2
  | 1, _, hb' =>
    have hb' : some (g 5, 24) = some (b', z') := hb'
    cases hb'
    rw [h5]
    exact apart_of_pt (by decide) (by decide) fun i hi j hj he => blk_not_got hres (by norm_num) hi
      (by simp [runtimeSyms]) hj he
  | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => simp at hro'

/-- The byte of a GOT slot is the same at two points. -/
theorem got_same {σ σ' : RtState} {d d' : DataMem} (h : GotSlots σ d) (h' : GotSlots σ' d') {l : Kraken.Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i) :=
  (GotSlots.byte h' hl hi).trans (GotSlots.byte h hl hi).symm

namespace RbSite
variable (h : RbSite k rt S σ0 T pool wp cell sc N start deep maxG nl n lane msg ps m0 L cap cs g st1 σ)
include h

/-- The ghosts of the GOT slots and of the stack argument at 583. -/
theorem got : g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memcpy" ∧ g 20 = off (rspOf m0) 8 := by
  have hc : Std1 nT = true := by decide +kernel
  have e4 := region1_eq h.cut hc (i := 4) (by decide)
  have e5 := region1_eq h.cut hc (i := 5) (by decide)
  have e6 := region1_eq h.cut hc (i := 6) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have : some (g 18, 8) = some (gotAddr "malloc", 8) := e4
    exact congrArg Prod.fst (Option.some.inj this)
  · have : some (g 19, 8) = some (gotAddr "memcpy", 8) := e5
    exact congrArg Prod.fst (Option.some.inj this)
  · have : some (g 20, 8) = some (off (rspOf m0) 8, 8) := e6
    exact congrArg Prod.fst (Option.some.inj this)

/-- The blocks at 583 are pairwise different. -/
theorem nodup : (rbL ps N deep n L g).Nodup := by
  have hla := h.site.since.disp.1.2.1
  refine List.Pairwise.imp_of_mem ?_ h.rebT.blks.apart
  rintro a b ha hb hab rfl
  have := (hla.2.2 a (h.site.live a ha)).2.2.2.2.1
  unfold Apart at hab
  omega

/-- **At 729**, from a walk that starts there: `bl` are the blocks that will be freed. -/
theorem at729 (R : RunEnd (h.site.call (2 ^ (N - deep) / 8)) (rbX N start deep maxG nl n msg ps m0 cs ev tb g) k
      st1.data st) {σ2 : RtState} {ls2 : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop}
    (h2 : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 (rbL ps N deep n L g) σ2 ls2 bs W st.data.dmem)
    {bl : List (BitVec 64 × Nat)}
    (hF : FreePre rt S (own2 σ2 bl) σ2 { m0 with dmem := st.data.dmem } ps msg.length bl) :
    At2 k { m0 with dmem := st.data.dmem } 608 (Out 608 [] (own2 σ2 bl) S { m0 with dmem := st.data.dmem })
      (Hp (own2 σ2 bl) { m0 with dmem := st.data.dmem }) fA
      (FreeG rt (own2 σ2 bl) { m0 with dmem := st.data.dmem } (gF g) σ2.live) (gF g) st (rtRel (own2 σ2 bl).own) := by
  have hc : Std1 nT = true := by decide +kernel
  have hC := h.site.ctx
  have hres := (h.reb.toArmPre.apart (reg m0 .rdi, 24) List.mem_cons_self).2.2
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608 := base17 h.cut
  have h5 : g 5 = reg m0 .rdi := h.cut.fixed.regs .rdi
  have hg : ∀ j ≤ 20, gF g j = g j := fun j hj => by
    unfold gF
    rw [ite_eq_right (by omega)]
  have hb : ∀ r < 7, (fA.envAt k (gF g) st.data).base r = (nT.envAt k g st1.data).base r := fun r hr =>
    base7 rfl rfl hg hr
  have hoff : ∀ i, 8 ≤ i → i < 616 → offRun i = true → st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 +
      BitVec.ofNat 64 i) = st1.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) := fun i h1 h2 h3 => by
    refine R.ended.frame i h1 h2 ?_
    have h3 := List.all_eq_true.mp h3
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · simpa using h3 w (List.mem_append_left _ hw)
    · simpa using h3 w (List.mem_append_right _ hw)
  have hG := hF.ground
  have b0 : (nT.envAt k g st1.data).base 0 = rspOf m0 - BitVec.ofNat 64 608 := Env.base_eq (by
    show (nT.regions g)[0]? = some (_, 616)
    rw [region1_eq h.cut hc (by decide)]; rfl)
  have b4 : (nT.envAt k g st1.data).base 4 = gotAddr "malloc" := Env.base_eq (by
    show (nT.regions g)[4]? = some (_, 8)
    rw [region1_eq h.cut hc (by decide)]; rfl)
  have b5 : (nT.envAt k g st1.data).base 5 = gotAddr "memcpy" := Env.base_eq (by
    show (nT.regions g)[5]? = some (_, 8)
    rw [region1_eq h.cut hc (by decide)]; rfl)
  have b7 : (fA.envAt k (gF g) st.data).base 7 = gotAddr "free" := Env.base_eq (n := 8) rfl
  refine again h.cut (by decide) rfl R.pc (by decide) rfl (by decide) hg (fun i hi => ?_)
    (held7 hF.ctx hG fun i hi => region1_eq h.cut hc hi)
    (slot7 hF.ctx hG hres rfl rfl ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5) rfl)
    (Cut2.match_of (fun p hp => ?_) (words_again [57] [⟨0, 320, 8, .lit 9223372036854775800⟩, ⟨7, 0, 8, .label "free"⟩]
      h.cut.m rfl (by decide) (by decide) hg (fun j hj => ?_) (by decide +kernel) (fun w hw hw' i hi => ?_)
      fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => by cases hp) (fun p hp => by cases hp))
    ⟨R.df, fun _ _ _ => rfl, σ2, ⟨h2.since.disp.1, fun a ha => .inl (.inl ha), fun _ _ hn => hn, rfl, rfl⟩, rfl⟩
  · have := hoff (608 + i) (by omega) (by omega) (by
      have : ∀ i < 8, offRun (608 + i) = true := by decide
      exact this i hi)
    have e : rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (608 + i) = off (rspOf m0) i := by
      rw [← addr_add, BitVec.sub_add_cancel]
    rw [e] at this
    rw [this]
    have hk := h.cut.m.known ⟨0, 608, 8, .var 16⟩ (by decide) i hi
    have hk : st1.data.dmem.get? ((nT.envAt k g st1.data).base 0 + BitVec.ofNat 64 (608 + i)) =
      some (NativeRustcX64.Sym.byteOf (g 16) i) := hk
    rw [b0, e, h.cut.fixed.ret] at hk
    rw [hk]
    refine (get?_of_word (fun j hj => ?_) hi).symm
    refine (stack_ok hC ?_).1
    obtain ⟨hS0, hS1⟩ := hC.stack
    have hlo := rsp_sub (x := rspOf m0) hS0
    have hat := Sym.toNat_add_ofNat (rspOf m0) j (by omega)
    show InRange _ _ _
    rw [inRange_iff (by omega)]
    omega
  · have hr := h.cut.m.regs
    simp only [fA, fc, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    have e2 : (Sym.ptr 2 0).eval (nT.envAt k g st1.data) = (Sym.ptr 2 0).eval (fA.envAt k (gF g) st.data) := by
      show (nT.envAt k g st1.data).base 2 + _ = (fA.envAt k (gF g) st.data).base 2 + _
      rw [hb 2 (by decide)]
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf st.data = (fA.envAt k (gF g) st.data).base 0 + BitVec.ofInt 64 8
      rw [hb 0 (by decide), b0]
      exact R.rsp
    · exact R.rbp.trans (hr .rbp (.var 59) rfl)
    · exact (R.r12.trans (hr .r12 (.ptr 2 0) rfl)).trans e2
    · exact R.rcx.trans (hr .r14 (.var 55) rfl)
    · exact (R.r14.trans (hr .r12 (.ptr 2 0) rfl)).trans e2
  · unfold gF
    rw [ite_eq_right (by simpa using hj)]
  · have hck : ∀ w ∈ fA.words, w ∈ nT.words → (w.r = 0 ∧ ((List.range w.n).all fun i => decide (8 ≤ w.off + i) &&
        decide (w.off + i < 616) && offRun (w.off + i)) = true) ∨ (w.r = 4 ∧ w.off = 0 ∧ w.n = 8) ∨
        (w.r = 5 ∧ w.off = 0 ∧ w.n = 8) := by decide +kernel
    have hg0 := h.site.since.disp.1.2.2
    have hg2 := h2.since.disp.1.2.2
    rcases hck w hw hw' with ⟨e, hk⟩ | ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩
    · have hk := List.all_eq_true.mp hk i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      rw [e, b0]
      exact hoff _ hk.1.1 hk.1.2 hk.2
    · rw [e, b4, e1, Nat.zero_add]
      exact got_same hg0 hg2 (by simp [runtimeSyms]) (by omega)
    · rw [e, b5, e1, Nat.zero_add]
      exact got_same hg0 hg2 (by simp [runtimeSyms]) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · show st.data.dmem.get? ((fA.envAt k (gF g) st.data).base 0 + BitVec.ofNat 64 (320 + i)) = _
      have hr : reg st1.data .r15 = (Sym.lit 9223372036854775800).eval (nT.envAt k g st1.data) :=
        h.cut.m.regs .r15 _ rfl
      have hb15 := ProverAsm.Bus.X64.LayoutOf.Body.byte_of_wordAt R.r15 hi
      rw [hr] at hb15
      rw [hb 0 (by decide), b0, ← addr_add]
      exact hb15
    · show st.data.dmem.get? ((fA.envAt k (gF g) st.data).base 7 + BitVec.ofNat 64 (0 + i)) =
        some (NativeRustcX64.Sym.byteOf (Kraken.label! "free").toBitVec i)
      rw [b7, Nat.zero_add]
      exact GotSlots.byte h2.since.disp.1.2.2 (by simp [runtimeSyms]) hi
  · simp only [fA, fc, labs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hb 4 (by decide)).trans b4
    · exact (hb 5 (by decide)).trans b5
    · exact b7
  · obtain rfl := List.mem_singleton.mp hp
    exact free_arg (m := { m0 with dmem := st.data.dmem }) (ex := []) rfl ((hg 17 (by decide)).trans h17)
      ((hg 20 (by decide)).trans h.got.2.2)

end RbSite

end

#guard_axioms held7
#guard_axioms slot7

end

end ProverAsm.Commit.X64.Rows
