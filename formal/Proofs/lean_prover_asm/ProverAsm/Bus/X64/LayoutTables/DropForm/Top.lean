module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Key
public import ProverAsm.Bus.X64.LayoutTables.DropForm.Walks
public import Elf.X64.Sym.Cfg.Rt

/-!
# `drop_glue::<Form>`: the call of `dying_next`

From the loop's head (`top`, the iterator after `k` entries), `dying_next` on the iterator and the
result; after it (`back`) the step taken: its blocks freed, the result its handle (`top_step`). Its
footprint is the runtime's memory, its scratch stack, the iterator and the result (in the frame,
`clim`) and the blocks it frees.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front IterAt HandleAt Hn
  DyingNextPre DyingNextPost dyingNextLabel count kvAt restBlocks apart_of_mem inRange_off inRange_nat)
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

/-- **`dying_next`'s contract, returning.** Its run never stops (`dyingNext_spec` reaches no stop
entry), so lane A's `DyingNextSpec` states it as `Spec`. -/
def DnSpec [Host] (rt : Runtime) (Sd : Nat) : Prop :=
  ∀ σ fr, Spec (Kraken.label! dyingNextLabel) (DyingNextPre rt Sd σ fr) (DyingNextPost rt Sd σ fr)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 : RtState} {t : Option Node} {h : Nat}
  {m0 : MachineData}

/-- The cuts' facts and measure at the loop's head and after `dying_next`. -/
theorem fact0 {g : Nat → BitVec 64} {d : MachineData} :
    fact rt σ0 t h m0 0 g d = ∃ k F, Pend rt σ0 t h m0 k F d := rfl
theorem fact1 {g : Nat → BitVec 64} {d : MachineData} :
    fact rt σ0 t h m0 1 g d = ∃ k F, Stepped rt σ0 t h m0 k F (g 20) (g 22) d := rfl
omit [Host] in
theorem μ0 {g : Nat → BitVec 64} {d : MachineData} : μ m0 0 g d = 4 * len m0 d + 3 := rfl
omit [Host] in
theorem μ1 {g : Nat → BitVec 64} {d : MachineData} :
    μ m0 1 g d = 4 * (len m0 d + if g 20 = 0 then 0 else 1) + 2 := rfl

omit [Host] in
/-- A `usize`'s word. -/
theorem word_usize {d : DataMem} {a : BitVec 64} {v : Nat} (hv : UsizeAt d a v) : word d a = BitVec.ofNat 64 v :=
  word_of_usizeAt hv

/-- **From the loop's head, `dying_next`**: after it the step taken, the measure smaller. -/
theorem top_step (hp : Placed code k) (C : Ctx rt S σ0 (formBlocks t) m0) (hdn : DnSpec rt Sd)
    (hSd : Sd + 128 ≤ S) (hN : ∀ n, t = some n → NodeAt m0.dmem h none n) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn top (fact rt σ0 t h m0 0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn back
      (fact rt σ0 t h m0 1) g' st' ∧ μ m0 1 g' st'.data < μ m0 0 g st.data) st := by
  obtain ⟨kk, F, hP⟩ := (fact0 ▸ hA.p : ∃ k F, Pend rt σ0 t h m0 k F st.data)
  obtain ⟨hkk, hM, hF, hperm, hit⟩ := hP
  have hT := C.T; have htop := C.top; have h128 := C.S128
  have hbase := C.base_toNat
  have hitn := C.it_toNat
  have houtn := C.out_toNat
  have r0 : (top.envAt k g st.data).regions[0]? = some (base m0, 136) := frame0 hA (by decide)
  have hb0 : (top.envAt k g st.data).base 0 = base m0 := Env.base_eq r0
  have hlen0 : len m0 st.data = cnt t - kk := len_frAt hkk hit
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wTop ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hww : writesWithin wTop.S0 [(0, 0, 8)] = true := by decide +kernel
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ (show wTop.S0.reg .rsp = some (.ptr 0 0) by decide +kernel)]
    show (top.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : reg st1.data .rdi = outA m0 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (show wTop.S0.reg .rdi = some (.ptr 0 80) by decide +kernel)]
    show (top.envAt k g st.data).base 0 + BitVec.ofInt 64 80 = _
    rw [hb0, show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 from rfl]
  have hrsi : reg st1.data .rsi = itA m0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (show wTop.S0.reg .rsi = some (.ptr 0 8) by decide +kernel)]
    show (top.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
  -- the leaf writes the return address only, below the iterator
  have hso := hm.sameOutside_within hA.wf hww
  have hio : ∀ i < 96, st1.data.dmem.get? (itA m0 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (itA m0 + BitVec.ofNat 64 i) := fun i hi => by
    have hn : ¬∃ p ∈ [(0, 0, 8)], ∃ b sz, (top.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
        b.toNat + p.2.1 ≤ (itA m0 + BitVec.ofNat 64 i).toNat ∧
        (itA m0 + BitVec.ofNat 64 i).toNat < b.toNat + p.2.2 := fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
    · exact hso _ hn
    simp only [List.mem_singleton] at hq
    subst hq
    rw [r0] at hb
    cases hb
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega), hitn] at h1 h2
    omega
  have hM1 : Mem rt σ0 m0 (formBlocks t) F st1.data := mem_leaf C hA (by decide) hm hww (by decide) hF hM
  have hnd := LayoutOf.DyingNext.nodup_of_apart C.pw (formBlocks_pos t)
  obtain ⟨hX, -⟩ := part_facts hperm hnd
  have hit1 : IterAt st1.data.dmem (itA m0) (frAt t h kk) :=
    iter_move hit hM hM1 (fun b hb => ⟨(hX b hb).1, (hX b hb).2.1, (hX b hb).2.1⟩) fun i hi => hio i (by omega)
  obtain ⟨σ, hrt, hpre⟩ := dn_pre C hSd hrsp hrdi hrsi hk1 ⟨hkk, hM1, hF, hperm, hit1⟩
  have hkeep1 := hM1.2.2
  -- the step's blocks
  have hsp := step_perm hkk hit
  have hXs : ∀ x ∈ (frAt t h kk).step.2.2, x ∈ formBlocks t ∧ x ∉ F := fun x hx => by
    have := (hX x (hsp.subset (List.mem_append_left _ hx)))
    exact ⟨this.1, this.2.1⟩
  let X := (frAt t h kk).step.2.2
  let Rc : BitVec 64 → Prop := fun a => σ.own a ∨ scratch st1.data Sd a ∨
    (∃ b ∈ X, InRange b.1 b.2 a) ∨ (st1.data.dmem.get? a).isNone
  -- a byte of the cut's regions is none of the callee's
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (top.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬Rc (b + BitVec.ofNat 64 i) := fun r b n hr i hi hc => by
    have hr2 : r < 2 := by
      have := (Cut.regions_get top.toCut g r).symm.trans hr
      rcases Nat.lt_or_ge r 2 with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none (by simp [top, mk, rs0]; omega)] at this; cases this
    have hmap := hA.wf.mapped r b n hr i hi
    match r, hr2 with
    | 0, _ =>
      rw [r0, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hx : (base m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 128 + i := by
        rw [toNat_add_ofNat _ _ (by omega), hbase]
      obtain ⟨-, -, hnb, -, -⟩ := frame_facts C (a := base m0 + BitVec.ofNat 64 i) (by omega) (by omega)
      rcases hc with hc | hc | ⟨x, hx', hin⟩ | hc
      · exact frame_not_own C hF hrt (by omega) (by omega) hc
      · have := (callee_out C hSd hrsp hc).2.1; omega
      · exact hnb ⟨x, (hXs x hx').1, hin⟩
      · have := hm.kept_ro hA.wf _ hmap; rw [Option.isNone_iff_eq_none.mp hc] at this; cases this
    | 1, _ =>
      have r1 : (top.envAt k g st.data).regions[1]? = some (gotAddr "free", 8) :=
        (std_regions hA (by decide)).2
      rw [r1, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hgs := C.pre.2.2.2.2.1.1 "free" (by simp [runtimeSyms])
      rcases hc with hc | hc | ⟨x, hx', hin⟩ | hc
      · rcases hrt.2.1 _ hc with h' | h' | ⟨f, hf, hin⟩
        · exact hgs.2.2 i hi h'
        · have := hgs.1.1 i hi
          unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
        · exact (C.blk f (hF f hf)).2.2.2.2.2.2.1 "free" (by simp [runtimeSyms]) i hi hin
      · exact C.pre.2.2.2.2.2 "free" (by simp [runtimeSyms]) i hi
          (callee_out C hSd hrsp hc).2.2
      · exact (C.blk x (hXs x hx').1).2.2.2.2.2.2.1 "free" (by simp [runtimeSyms]) i hi hin
      · have := hm.kept_ro hA.wf _ hmap; rw [Option.isNone_iff_eq_none.mp hc] at this; cases this
  refine Eventually.mono (At2.call hA hm hpc (hdn σ (frAt t h kk)) hpre rfl (σ := []) (res := [])
    (resM := resDn) (p := 2) (lim := [(0, 0, 8)]) (clim := [(0, 8, 104)]) (cp := []) (Rc := Rc)
    (P' := fun g' d => fact rt σ0 t h m0 1 g' d ∧ μ m0 1 g' d < μ m0 0 g st.data) e_top_back ?_)
    fun st2 h2 => ⟨_, { h2 with p := h2.p.1 }, h2.p.2⟩
  intro st2 ⟨σ', hrp, hna, hlv, hit2, hh2, hdf2⟩
  rw [hrsi, hrdi] at hrp hna
  rw [hrsi] at hit2
  rw [hrdi] at hh2
  have hM2 := mem_dn C hSd hrsp hk1 hF hrt hkeep1 (fun x hx => (hXs x hx).1) hrp hna hlv hdf2
  have hk2 : Kept m0.dmem st2.data.dmem := hk1.trans hrp.1.2
  have hg20 : gC [] [] resDn (top.envAt k g st.data) st2.data 20 = word st2.data.dmem (outA m0) := by
    show word st2.data.dmem ((top.envAt k g st.data).base 0 + BitVec.ofNat 64 80) = _
    rw [hb0]
  have hg22 : gC [] [] resDn (top.envAt k g st.data) st2.data 22 =
      word st2.data.dmem (off (outA m0) 16) := by
    show word st2.data.dmem ((top.envAt k g st.data).base 0 + BitVec.ofNat 64 96) = _
    rw [hb0, off, addr_add]
  refine ⟨CallEff.mk (hrp.2.2.2.1.mono fun a ha => ?_) (fun a ha => ?_) hreg hrp.1.2 hrp.1.1,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a ha => ha.elim (fun ha => .inl (covered_all (ex := exOf [] resDn) (gC_gok _ _ _ _ _)
      (by decide +kernel) ha)) (fun ha => ha.elim), ?_⟩
  · -- the callee's writes
    have hin : ∀ {lo hi : Nat}, 8 ≤ lo → hi ≤ 104 →
        (rspOf m0).toNat - 128 + lo ≤ a.toNat → a.toNat < (rspOf m0).toNat - 128 + hi →
        InLim (top.envAt k g st.data) [(0, 8, 104)] a := fun h1 h2 h3 h4 =>
      ⟨(0, 8, 104), List.mem_singleton_self _, base m0, 136, r0, by dsimp only; rw [hbase]; omega,
        by dsimp only; rw [hbase]; omega⟩
    have h64 : (off (itA m0) 64).toNat = (rspOf m0).toNat - 56 := by
      rw [off, toNat_add_ofNat _ _ (by omega), hitn]; omega
    rcases ha with ha | ha | (ha | ha | ha | ha) | ha
    · exact .inr (.inl (Or.inl ha))
    · exact .inr (.inl (Or.inr (Or.inl ha)))
    · rw [inRange_iff (by omega), hitn] at ha
      exact .inl (hin (lo := 8) (hi := 40) (by omega) (by omega) (by omega) (by omega))
    · rw [inRange_iff (by omega), h64] at ha
      exact .inl (hin (lo := 72) (hi := 80) (by omega) (by omega) (by omega) (by omega))
    · rw [inRange_iff (by omega), houtn] at ha
      exact .inl (hin (lo := 80) (hi := 104) (by omega) (by omega) (by omega) (by omega))
    · exact .inr (.inl (Or.inr (Or.inr (Or.inl ha))))
    · exact .inr (.inl (Or.inr (Or.inr (Or.inr ha))))
  · -- the callee's footprint
    rcases ha with ha | ha | ⟨x, hx, hin⟩ | ha
    · rcases hrt.2.1 a ha with h' | h' | ⟨f, hf, hin⟩
      · exact .inl (.inl h')
      · exact .inr h'
      · exact .inl (.inr (.inr ⟨f, hF f hf, hin⟩))
    · exact .inl (callee_out C hSd hrsp ha).1
    · exact .inl (.inr (.inr ⟨x, (hXs x hx).1, hin⟩))
    · exact .inr (LayoutTables.unm_of_kept hk1 ha)
  · -- the step
    have hperm2 : (F ++ (X ++ ((frAt t h kk).step.1.blocks ++ keysOf t kk))).Perm (formBlocks t) := by
      have := hsp.append_right (keysOf t kk)
      simp only [List.append_assoc] at this hperm
      exact (this.append_left F).trans hperm
    have hS : Stepped rt σ0 t h m0 kk (F ++ X) (gC [] [] resDn (top.envAt k g st.data) st2.data 20)
        (gC [] [] resDn (top.envAt k g st.data) st2.data 22) st2.data := by
      refine ⟨hkk, hM2, fun f hf => ?_, by simpa only [List.append_assoc] using hperm2, hit2, hh2, ?_, ?_⟩
      · rcases List.mem_append.mp hf with hf | hf
        · exact hF f hf
        · exact (hXs f hf).1
      · rw [hg20]
        cases hs : (frAt t h kk).step.2.1 with
        | none => rw [hs] at hh2; rw [word_usize hh2]; rfl
        | some x => rw [hs] at hh2; rw [word_usize hh2.1]; simp
      · intro x hx
        rw [hx] at hh2
        rw [hg22, word_usize hh2.2.2]
    refine ⟨by rw [fact1]; exact ⟨kk, F ++ X, hS⟩, ?_⟩
    rw [μ1, μ0, hlen0, hg20]
    by_cases hlt : kk < cnt t
    · obtain ⟨n, rfl, hs⟩ := step_some (h := h) hlt
      rw [hs] at hh2 hit2
      obtain ⟨-, -, -, -, -, ha0, -, -⟩ := kv_facts C (hN n rfl) (by simpa [cnt] using hlt)
      rw [word_usize hh2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq, len_of_usize hit2.2.2.2.2.2.1]
      simp only [ha0, ↓reduceIte]
      simp only [cnt] at hlt ⊢
      omega
    · obtain ⟨hs1, hs2⟩ := step_none (t := t) (h := h) (k := kk) (by omega)
      rw [hs2] at hh2
      rw [hs1] at hit2
      rw [word_usize hh2, len_of_usize hit2.2]
      simp

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
