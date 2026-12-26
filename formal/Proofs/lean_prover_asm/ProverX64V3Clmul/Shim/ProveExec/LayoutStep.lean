module

public import ProverX64V3Clmul.Shim.ProveExec.Frag69
public import ProverX64V3Clmul.Shim.ProveExec.Across

/-!
# `cpu::prove_execution` across the `layout_of` fragment (B2.7)

`at2_across69`: from the cut at 69 (`c69`), an exit of the fragment is at a cut of the function again.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec.G0
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept wfro_of)

@[expose] public section

/-! ## Bytes -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ0 σ' : RtState} {m0 d d' : MachineData} {fr : List HeapBlock}

/-- A byte the fragment uses of the stack: on the function's stack, and its outer memory or the return slot. -/
theorem scratch69 (h : Hyp rt S Sc σ0 m0 fr) (hrsp : rspOf d = base m0 + BitVec.ofNat 64 8) {a : BitVec 64}
    (ha : scratch d (Sc + 8) a) : scratchRet m0 S a ∧ (Out σ0 S m0 fr a ∨ InRange (base m0) 8 a) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id h.rt
  have hS := h.hS
  have hfs : frameSize = 2944 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  have hlo := rsp_sub (x := rspOf m0) hS0
  have ht : (rspOf d).toNat = (rspOf m0).toNat - 2936 := by
    rw [hrsp, toNat_add_ofNat _ _ (by omega), hb]
    omega
  unfold scratch at ha
  rw [inRange_iff (by rw [rsp_sub (by omega), ht]; omega), rsp_sub (by omega), ht] at ha
  refine ⟨?_, ?_⟩
  · unfold scratchRet
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  by_cases hc : a.toNat < (base m0).toNat
  · refine .inl (.inr (.inl ?_))
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  · refine .inr ?_
    rw [inRange_iff (by omega)]
    omega

omit [Kraken.Labels] in
/-- **The frame's bytes the fragment may write**: its slots but `144` and `192`, region `0`'s offsets `8` more. -/
theorem frame69 (hrsp : rspOf d = base m0 + BitVec.ofNat 64 8) {a : BitVec 64}
    (ha : InRegions (proveLayoutOfLoc.frame d) a) :
    ∃ i, 8 ≤ i ∧ i < 2896 ∧ (i < 152 ∨ 160 ≤ i) ∧ (i < 200 ∨ 208 ≤ i) ∧ a = base m0 + BitVec.ofNat 64 i := by
  have hx : ∀ o i, frameAt d o + BitVec.ofNat 64 i = base m0 + BitVec.ofNat 64 (8 + o + i) := fun o i ↦ by
    show off (rspOf d) o + _ = _
    unfold off
    rw [hrsp, addr_add, addr_add, Nat.add_assoc]
  obtain ⟨r, hr, hin⟩ := ha
  have hr' : r ∈ ([(0, 144), (152, 40), (200, 2688)] : List (Nat × Nat)).map fun r ↦ (frameAt d r.1, r.2) := hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · have hi' : i < 144 := hi
    exact ⟨8 + 0 + i, by omega, by omega, by omega, by omega, hx _ _⟩
  · have hi' : i < 40 := hi
    exact ⟨8 + 152 + i, by omega, by omega, by omega, by omega, hx _ _⟩
  · have hi' : i < 2688 := hi
    exact ⟨8 + 200 + i, by omega, by omega, by omega, by omega, hx _ _⟩

/-- **The function's byte the fragment does not write is as before it.** -/
theorem keep69 (h : Hyp rt S Sc σ0 m0 fr) (hrsp : rspOf d = base m0 + BitVec.ofNat 64 8) {W : BitVec 64 → Prop}
    (hfr : FragRt rt (Sc + 8) σ0 σ' W d d') (hk : Kept m0.dmem d.dmem) {a : BitVec 64} (ha : Ent σ0 S m0 fr a)
    (h8 : ¬ InRange (base m0) 8 a) (hWa : ¬ W a) : d'.dmem.get? a = d.dmem.get? a :=
  hfr.2.2.2.2.2 a fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact ha.2 (.inl hx)
    · exact (scratch69 h hrsp hx).2.elim ha.2 h8
    · exact not_ent (.inr (.inl (unm_of_kept hk hx))) ha
    · exact hWa hx

/-- **A given block's byte is as before the fragment**, whose writes `W` are the frame's or the result's. -/
theorem given69 (h : Hyp rt S Sc σ0 m0 fr) (hrsp : rspOf d = base m0 + BitVec.ofNat 64 8) {W : BitVec 64 → Prop}
    (hW : ∀ a, W a → InRegions (proveLayoutOfLoc.frame d) a ∨ InRange (reg m0 .rdi) 16 a)
    (hfr : FragRt rt (Sc + 8) σ0 σ' W d d') (hk : Kept m0.dmem d.dmem) {b : HeapBlock} (hb : b ∈ fr) {i : Nat}
    (hi : i < b.2) : d'.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
  hfr.2.2.2.2.2 _ fun hx ↦ by
    have hla := h.rt.2.2.1
    have hin : InRegions fr (b.1 + BitVec.ofNat 64 i) := ⟨b, hb, inRange_add hi⟩
    rcases hx with hx | hx | hx | hx
    · exact hla.1 b (h.frLive b hb) i hi hx
    · exact h.frStack _ (scratch69 h hrsp hx).1 hin
    · have := hk _ ((hla.2.2 b (h.frLive b hb)).1 i hi)
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
    · rcases hW _ hx with hx | hx
      · obtain ⟨j, -, hj, -, -, e⟩ := frame69 hrsp hx
        exact h.frStack _ (by rw [e]; exact scratchRet_frame h.rt h.hS0 (by show j < 2952; omega)) hin
      · exact h.frObjs _ hin ⟨(reg m0 .rdi, 296), List.mem_cons_self .., Nat.lt_of_lt_of_le hx
          (show 16 ≤ 296 by decide)⟩

/-- A byte the runtime owned or that was unmapped at the entry is off the call's stack. -/
theorem not_stack (h : Hyp rt S Sc σ0 m0 fr) {a : BitVec 64} (ha : σ0.own a ∨ Unm m0 a) : ¬ scratchRet m0 S a := by
  obtain ⟨⟨-, -, hmap⟩, -, -, hscr, -⟩ := id h.rt
  intro hs
  rcases ha with ha | ha
  · exact hscr a hs ha
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hs
    have := hmap i hi
    unfold Unm at ha
    rw [Option.isNone_iff_eq_none.mp ha] at this
    cases this

end

/-! ## The cut after the fragment -/

/-- Where the words of G0's cuts are: the saved run and `&unconstrained_reads`, the pushes and the return address in
the frame, `free`'s GOT slot. -/
private theorem words69 : ∀ w ∈ c69.words, w.n = 8 ∧
    ((w.r = 0 ∧ (w.off = 152 ∨ w.off = 200 ∨ 2896 ≤ w.off ∧ w.off ≤ 2944)) ∨ (w.r = 4 ∧ w.off = 0)) := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 σ' : RtState} {m0 d' : MachineData} {fr : List HeapBlock}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the cut at 69 to a cut after the fragment**, whose writes `W` are the frame's or the result's first 16
bytes: the words G0's cuts hold are off them. -/
theorem at2_across69 (h : Hyp rt S Sc σ0 m0 fr) (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c69 P g st)
    (hrsp : rspOf st.data = base m0 + BitVec.ofNat 64 8) {W : BitVec 64 → Prop}
    (hW : ∀ a, W a → InRegions (proveLayoutOfLoc.frame st.data) a ∨ InRange (reg m0 .rdi) 16 a)
    (hfr : FragRt rt (Sc + 8) σ0 σ' W st.data d') {i ret : Nat} {regs : List (Reg64 × Sym)}
    (hregs : ∀ p ∈ regs, reg d' p.1 = p.2.eval ((mk i regs dRes ret).envAt k g d')) (hP : P' g d') :
    At2 k m0 frameSize (Out σ0 S m0 fr) NoH (mk i regs dRes ret) P' g ⟨d', Host.addrOf (k + i)⟩ := by
  have hk : Kept m0.dmem st.data.dmem := hA.kept
  have hk' : Kept st.data.dmem d'.dmem := hfr.2.2.2.1
  have he : (c69.envAt k g st.data).regions = frameRs m0 := envAt_regions hA
  have he' : ((mk i regs dRes ret).envAt k g d').regions = frameRs m0 := he
  obtain ⟨h1, h2⟩ := h.frame_facts
  have hb0 : ((mk i regs dRes ret).envAt k g d').base 0 = base m0 :=
    Env.base_eq (n := frameSize + 8) (by rw [he']; rfl)
  have hb4 : ((mk i regs dRes ret).envAt k g d').base 4 = gotAddr "free" :=
    Env.base_eq (n := 8) (by rw [he']; rfl)
  have hfb := base_toNat (m0 := m0) (by have := h.hS0; have := h.rt.1.1; omega)
  have hnw0 : (base m0).toNat + 2952 ≤ 2 ^ 64 := (h1 _ (List.mem_cons_self ..)).1
  have hnw1 : (reg m0 .rdi).toNat + 296 ≤ 2 ^ 64 := (h1 (reg m0 .rdi, 296) (by simp [frameRs])).1
  have hnw4 : (gotAddr "free").toNat + 8 ≤ 2 ^ 64 := (h1 (gotAddr "free", 8) (by simp [frameRs])).1
  have ht : ∀ j < 2952, (base m0 + BitVec.ofNat 64 j).toNat = (base m0).toNat + j := fun j hj ↦
    toNat_add_ofNat _ _ (by omega)
  have h2' := h2
  simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, false_implies, implies_true] at h2'
  obtain ⟨⟨a01, -, -, a04⟩, ⟨-, -, a14⟩, -⟩ := h2'
  unfold Apart at a01 a04 a14
  have h01 : (base m0).toNat + 2952 ≤ (reg m0 .rdi).toNat ∨ (reg m0 .rdi).toNat + 296 ≤ (base m0).toNat := a01
  have h04 : (base m0).toNat + 2952 ≤ (gotAddr "free").toNat ∨ (gotAddr "free").toNat + 8 ≤ (base m0).toNat := a04
  have h14 : (reg m0 .rdi).toNat + 296 ≤ (gotAddr "free").toNat ∨
      (gotAddr "free").toNat + 8 ≤ (reg m0 .rdi).toNat := a14
  -- a written byte in numbers
  have hWn : ∀ a, W a → (∃ j, 8 ≤ j ∧ j < 2896 ∧ (j < 152 ∨ 160 ≤ j) ∧ (j < 200 ∨ 208 ≤ j) ∧
      a.toNat = (base m0).toNat + j) ∨ ((reg m0 .rdi).toNat ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 16) :=
    fun a ha ↦ by
      rcases hW a ha with ha | ha
      · obtain ⟨j, j1, j2, j3, j4, rfl⟩ := frame69 hrsp ha
        exact .inl ⟨j, j1, j2, j3, j4, ht j (by omega)⟩
      · rw [inRange_iff (by omega)] at ha
        exact .inr ha
  -- a word the cut holds is as at 69
  have hword : ∀ w ∈ c69.words, ∀ j < w.n,
      d'.dmem.get? (((mk i regs dRes ret).envAt k g d').base w.r + BitVec.ofNat 64 (w.off + j)) =
        st.data.dmem.get? (((mk i regs dRes ret).envAt k g d').base w.r + BitVec.ofNat 64 (w.off + j)) := by
    intro w hw j hj
    obtain ⟨hn, hpos⟩ := words69 w hw
    rw [hn] at hj
    rcases hpos with ⟨hr, ho⟩ | ⟨hr, ho⟩
    · rw [hr, hb0]
      have hlt : w.off + j < 2952 := by omega
      have hta := ht _ hlt
      refine keep69 h hrsp hfr hk (ent_frame h.rt h.hS0 h.frStack hlt) (fun h8 ↦ ?_) fun hw' ↦ ?_
      · rw [inRange_iff (by omega), hta] at h8
        omega
      · rcases hWn _ hw' with ⟨l, l1, l2, l3, l4, e⟩ | e
        · rw [hta] at e
          omega
        · rw [hta] at e
          omega
    · rw [hr, hb4, ho, Nat.zero_add]
      have hta : (gotAddr "free" + BitVec.ofNat 64 j).toNat = (gotAddr "free").toNat + j :=
        toNat_add_ofNat _ _ (by omega)
      refine keep69 h hrsp hfr hk (h.got_ent.2 j hj) (fun h8 ↦ ?_) fun hw' ↦ ?_
      · rw [inRange_iff (by omega), hta] at h8
        omega
      · rcases hWn _ hw' with ⟨l, l1, l2, l3, l4, e⟩ | e
        · rw [hta] at e
          omega
        · rw [hta] at e
          omega
  -- the words' values do not depend on the memory
  have hval : ∀ w ∈ c69.words, w.v.eval ((mk i regs dRes ret).envAt k g d') = w.v.eval (c69.envAt k g st.data) := by
    intro w hw
    have hw' : w ∈ keepWords ++ gotW ++ execW := hw
    simp only [keepWords, gotW, execW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl) | rfl | rfl <;> rfl
  have hm : Match ((mk i regs dRes ret).envAt k g d') (mk i regs dRes ret).S d' := by
    refine Cut2.match_of (c := mk i regs dRes ret) (g := g) (d := d') (ret := (Host.addrOf (k + ret)).toBitVec)
      (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ absurd hp List.not_mem_nil)
      (fun p hp ↦ absurd hp List.not_mem_nil) fun p hp ↦ absurd hp List.not_mem_nil
    · rcases List.mem_cons.mp hp with rfl | hp
      · refine (hfr.1.trans hrsp).trans ?_
        show _ = ((mk i regs dRes ret).envAt k g d').base 0 + BitVec.ofInt 64 8
        rw [hb0]
        rfl
      · exact hregs p hp
    · refine (hword w hw j hj).trans ((hA.m.known w hw j hj).trans ?_)
      exact congrArg (fun v ↦ some (Sym.byteOf v j)) (hval w hw).symm
    · have hp' : p = (gotLabel "free", 4) := List.mem_singleton.mp hp
      subst hp'
      exact hb4
  have hlim0 : ∀ a, (base m0).toNat ≤ a.toNat → a.toNat < (base m0).toNat + 2944 →
      InLim ((mk i regs dRes ret).envAt k g d') dRes a := fun a ha hb ↦
    ⟨(0, 0, 2944), List.mem_cons_self .., base m0, frameSize + 8, by rw [he']; rfl, by
      show (base m0).toNat + 0 ≤ a.toNat
      omega, hb⟩
  refine At2.across (B := mk i regs dRes ret) hA (fun _ _ ↦ rfl)
    (wfro_of (by rw [he']; exact fun q hq ↦ (h1 q hq).1)
      (by rw [he']; exact fun q hq j hj ↦ hk' _ (hk _ ((h1 q hq).2 j hj).1)) (by rw [he']; exact h2))
    hm hk' hfr.2.2.2.2.2 (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    (fun r b n hr _ j hj ↦ ((h.regions_ent (rs := (mk i regs dRes ret).regions g) he' hr).2 j hj).2)
    (fun r hr ↦ absurd hr List.not_mem_nil) hP
  · rcases ha with ha | ha | ha | ha
    · exact .inr (.inr (.inl (.inl ha)))
    · rcases (scratch69 h hrsp ha).2 with ha | ha
      · exact .inr (.inr (.inl ha))
      · rw [inRange_iff (by omega)] at ha
        exact .inl (hlim0 a ha.1 (by omega))
    · exact .inr (.inr (.inr (unm_of_kept hk ha)))
    · rcases hWn a ha with ⟨j, -, j2, -, -, e⟩ | ⟨e1, e2⟩
      · exact .inl (hlim0 a (by omega) (by omega))
      · refine .inl ⟨(1, 0, 32), List.mem_cons_of_mem _ (List.mem_cons_self ..), reg m0 .rdi, 296, by
          rw [he']; rfl, ?_, ?_⟩
        · show (reg m0 .rdi).toNat + 0 ≤ a.toNat
          omega
        · show a.toNat < (reg m0 .rdi).toNat + 32
          omega
  · rcases ha with ⟨q, hq, b, sz, hb, h1', h2''⟩ | ha
    · have hq' : q = (0, 0, 2944) := List.mem_singleton.mp hq
      subst hq'
      exact .inl ⟨(0, 0, 2944), List.mem_cons_self .., b, sz, hb, h1', h2''⟩
    · exact ha.elim

end

end

end ProverX64V3Clmul.Shim.ProveExec
