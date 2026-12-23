module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.PushStep

/-!
# `leaf::add_term`: the returns from `slot`, `zl` and `ze`

`slot_step`: the term stored after the elements, the length one more (`addTerm_push`). `zl_step`: the last
element moved over element `j`, the length one less (`addTerm_swap`). `ze_step`: element `j`, the last,
dropped (`addTerm_pop`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverAsm.Bus.X64.Coarsen (eq64 add64 sub64 load_usize df_leaf usize_leaf)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The runtime owns none of the `Vec` while it owns only what it owned, what was no data memory or the
entry's buffer. -/
theorem vec_notOwned_of (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {σ : RtState} {d : MachineData}
    (hσ : RtIn rt σ0 m0 (Xb tp cap) σ d) : Statement.TranscriptTier.NotOwned σ [(reg m0 .rdi, 24)] := by
  rintro p ⟨r, hr, hin⟩ ho
  rw [List.mem_singleton] at hr
  subst hr
  exact (own0_of_range hS hpre (.inl hin)).not (hσ.2.2.2 p ho)

/-- **At `slot`**: the term stored, the return. -/
theorem slot_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap slot (PSlot rt σ0 m0 ts t tp cap S) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 ts t tp cap m0) st := by
  obtain ⟨hdf, e19, hn, hT, σ, cap', hσ, hB⟩ := hA.p
  have hnb := hB.newB hpre
  obtain ⟨hlt, hlive, h63, hp0, hp8, hc, hpp, hel, hkl, hh⟩ := id hB
  obtain ⟨hmB, hnwB, -, -, -, hendB⟩ := hσ.2.1.2.2 _ hlive
  dsimp only at hmB hnwB hendB
  obtain ⟨-, oV, oT⟩ := regs_own0 hS hpre
  obtain ⟨⟨⟨hnR, -⟩, -, -⟩, ⟨⟨hnS, -⟩, -, -⟩, -⟩ := pre_regions hpre
  unfold NoWrap at hnR hnS hnwB
  have hfx := hA.fixed
  have hb1 : (slot.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show [(g 17, 40), (g 5, 24), (g 4, 48), (g 32, 48)][1]? = _; rw [show g 5 = reg m0 .rdi from hfx.regs .rdi]; rfl
  have hb2 : (slot.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 48) := by
    show [(g 17, 40), (g 5, 24), (g 4, 48), (g 32, 48)][2]? = _; rw [show g 4 = reg m0 .rsi from hfx.regs .rsi]; rfl
  have h32 : g 32 = g 18 + BitVec.ofNat 64 (48 * ts.size) := by
    have := hA.m.aliases (.bin .add .W64 (.var 18) (times48 (.var 19))) 3 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      Env.base_eq (b := g 32) (n := 48) rfl] at this
    rw [← this]
    show BinOp.apply .add .W64 (g 18) ((times48 (.var 19)).eval (slot.envAt k g st.data)) = _
    rw [add64, times48_eval (x := .var 19) (env := slot.envAt k g st.data) e19 (by omega)]
  have hb3 : (slot.envAt k g st.data).regions[3]? = some (g 18 + BitVec.ofNat 64 (48 * ts.size), 48) := by
    rw [← h32]; rfl
  have hst : (g 18 + BitVec.ofNat 64 (48 * ts.size)).toNat = (g 18).toNat + 48 * ts.size :=
    toNat_add_ofNat _ _ (by omega)
  -- the `Vec` and the new buffer, apart
  have hapV : Apart (g 18) (48 * cap') (reg m0 .rdi) 24 := hnb.apart (by omega) (by decide) oV
  unfold Apart at hapV
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wSlot ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hw := ww_of_exit slot_exit
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have hR : ∀ a, InLim (slot.envAt k g st.data) [(3, 0, 48), (1, 16, 24)] a →
      ((g 18).toNat + 48 * ts.size ≤ a.toNat ∧ a.toNat < (g 18).toNat + 48 * ts.size + 48) ∨
        ((reg m0 .rdi).toNat + 16 ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24) := fun a h => by
    rcases inLim_pair h with h | h
    · have := inLim_lohi hb3 h; rw [hst] at this; exact .inl ⟨by omega, by omega⟩
    · exact .inr (inLim_lohi hb1 h)
  have hσ' : RtIn rt σ0 m0 (Xb tp cap) σ st'.data := rtIn_write hpre hσ hso hk fun a ha => by
    rcases hR a ha with h | h
    · exact .inr (.inr ⟨_, hlive, (inRange_iff hnwB).mpr ⟨by omega, by omega⟩⟩)
    · exact .inr (.inl ((inRange_iff hnR).mpr ⟨by omega, by omega⟩))
  obtain ⟨e1, e2, hpost⟩ := exit_post hS hpre hA rfl hm hpc slot_exit (by decide) hσ'
  have hvec : ∀ o, o + 8 ≤ 16 → ∀ i < 8, ¬InLim (slot.envAt k g st.data) [(3, 0, 48), (1, 16, 24)]
      (reg m0 .rdi + BitVec.ofNat 64 (o + i)) := fun o ho i hi h => by
    have := (vec_toNat hS hpre (i := o + i) (by omega)).1
    rcases hR _ h with h | h <;> omega
  refine .done _ ⟨e1, e2, σ, g 18, cap', hpost, (df_leaf hm).trans hdf, hkl, vec_notOwned_of hS hpre hσ', ?_,
    ProverAsm.Bus.X64.UsizeAt.of_eq hc fun i hi => hso _ (by
      have := hvec 0 (by omega) i hi; rwa [Nat.zero_add] at this), .inr hlive, ?_⟩
  · rw [show addTerm ts t = ts.push t from addTerm_push hn]
    refine termsAt_of (cap' := cap') (ProverAsm.Bus.X64.UsizeAt.of_eq hc fun i hi => hso _ (by
      have := hvec 0 (by omega) i hi; rwa [Nat.zero_add] at this))
      (ProverAsm.Bus.X64.UsizeAt.of_eq hpp fun i hi => hso _ (by rw [off, addr_add]; exact hvec 8 (by omega) i hi))
      ?_ (by simp; omega) (by omega) hp0 hp8 fun i hi => ?_
    · have := usize_leaf hm hb1 (off := 16) (by decide) slot_w.2
      rw [show (Sym.bin .add .W64 (.var 19) (.lit 1)).eval (slot.envAt k g st.data) =
          BitVec.ofNat 64 (ts.size + 1) from by
        show BinOp.apply .add .W64 (g 19) (BitVec.ofNat 64 1) = _
        rw [add64, e19, ← BitVec.ofNat_add], BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simpa using this
    · rw [Array.size_push] at hi
      rcases Nat.lt_or_ge i ts.size with hi' | hi'
      · rw [Array.getElem_push_lt hi']
        refine TermAt.move (hel i hi') fun b hb => hso _ fun h => ?_
        have := toNat_add_ofNat (g 18) (48 * i + b) (by omega)
        rw [off, addr_add] at h
        rcases hR _ h with h | h
        · omega
        · omega
      · obtain rfl : i = ts.size := by omega
        rw [Array.getElem_push_eq]
        refine TermAt.move hT fun b hb => ?_
        rw [off, copy48 hm hA.wf hb3 hb2 le_rfl slot_w.1 b hb]
        rfl
  · rcases hh with ⟨h1, h2⟩ | hh
    · exact .inl (by rw [h1, h2])
    · exact .inr ⟨by omega, .inr ⟨48 * cap', le_rfl, Handed.kept hh hk, hlive⟩⟩

/-- The facts of a removal's return. -/
theorem zero_exit (hpre : AddTermPre rt S σ0 ts t tp cap m0) {Q : Nat → (Nat → BitVec 64) → Prop}
    {c : Cut2} (hrs : c.rs.take 4 = [(17, 40), (5, 24), (4, 48), (28, 48)]) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtA k m0 σ0 S tp cap c (PZero rt σ0 m0 ts t tp cap Q) g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [(3, 0, 48), (1, 16, 24)] = true) :
    ∃ j, ∃ hj : j < ts.size, ts[j].1 = t.1 ∧ NoneBefore ts t j ∧ ts[j].2 + t.2 = 0 ∧ Q j g ∧
      (c.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) ∧
      (c.envAt k g st.data).regions[3]? = some (tp + BitVec.ofNat 64 (48 * j), 48) ∧ g 19 = BitVec.ofNat 64 ts.size ∧
      RtIn rt σ0 m0 (Xb tp cap) σ0 st'.data ∧ st'.data.df = false ∧
      SameOutside st.data.dmem st'.data.dmem (fun a => ((tp.toNat + 48 * j ≤ a.toNat ∧ a.toNat < tp.toNat + 48 * j + 48) ∨
        ((reg m0 .rdi).toNat + 16 ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24))) ∧
      SameOutside m0.dmem st.data.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 32) 40 a ∨
        InRange (tp + BitVec.ofNat 64 (48 * j + 24)) 24 a) := by
  obtain ⟨hdf, hσ, ⟨e18, e19, e20⟩, j, hj, e26, e28, heq, hn, hc0, hQ, hcoef⟩ := hA.p
  obtain ⟨hle, h63⟩ := len_bound hpre
  obtain ⟨hlive, -, hnwB, -, hend⟩ := pre_buf hpre (by omega)
  obtain ⟨⟨⟨hnR, -⟩, -, -⟩, -⟩ := pre_regions hpre
  unfold NoWrap at hnR hnwB
  have hfx := hA.fixed
  have hr1 : c.rs[1]? = some (5, 24) := by have := congrArg (·[1]?) hrs; simpa using this
  have hr3 : c.rs[3]? = some (28, 48) := by have := congrArg (·[3]?) hrs; simpa using this
  have hb1 : (c.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show (c.regions g)[1]? = _
    rw [Cut.regions_get, hr1, show reg m0 .rdi = g 5 from (hfx.regs .rdi).symm]; rfl
  have hb3 : (c.envAt k g st.data).regions[3]? = some (tp + BitVec.ofNat 64 (48 * j), 48) := by
    show (c.regions g)[3]? = _
    rw [Cut.regions_get, hr3, ← e28]; rfl
  have hbt := elt_toNat hpre (n := 48 * j) (by omega)
  have hso := hm.sameOutside_within hA.wf hw
  have hR : ∀ a, InLim (c.envAt k g st.data) [(3, 0, 48), (1, 16, 24)] a →
      ((tp.toNat + 48 * j ≤ a.toNat ∧ a.toNat < tp.toNat + 48 * j + 48) ∨
        ((reg m0 .rdi).toNat + 16 ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + 24)) := fun a h => by
    rcases inLim_pair h with h | h
    · have := inLim_lohi hb3 h; rw [hbt] at this; exact .inl ⟨by omega, by omega⟩
    · exact .inr (inLim_lohi hb1 h)
  refine ⟨j, hj, heq, hn, hc0, hQ, hb1, hb3, e19, rtIn_write hpre hσ hso (hm.kept_ro hA.wf) fun a ha => ?_,
    (df_leaf hm).trans hdf, hso.mono fun a h => hR a h, hcoef⟩
  rcases hR a ha with h | h
  · exact .inr (.inr ⟨_, hlive, (inRange_iff hnwB).mpr ⟨by omega, by omega⟩⟩)
  · exact .inr (.inl ((inRange_iff hnR).mpr ⟨by omega, by omega⟩))

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
