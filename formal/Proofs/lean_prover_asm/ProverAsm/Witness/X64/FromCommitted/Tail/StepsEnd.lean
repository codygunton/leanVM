module

public import ProverAsm.Witness.X64.FromCommitted.Tail.StepsPad
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Witness.X64.FromCommitted.Tail.Walks

/-!
# `from_committed` after the tasks: the `Witness` and the return

- `t362_step`, `t366_step`: `malloc` of the `Vec<Extent>`'s buffer, a region of its own from `t368` on;
- `t368_step`: the extent and the `Witness` written (`from_extents`' `assert!`s hold); the slots' `Vec` freed, if
  there is one: `RtFin` the runtime then;
- `t416_exit`: the return, `TailPost`.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Witness.X64.BlockLanes.Into (tabs tls0 noCell)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange own_or_unm)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne wordAt_of_known)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx} {g : Nat → BitVec 64} {st : MachineState}

/-- After the `malloc` of the `Vec<Extent>`'s buffer. -/
def P366 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ (g 36 ≠ 0 → (g 36).toNat % 8 = 0 ∧ PadSt x g d.dmem ∧
    RtNow x ((g 36, 40) :: padBs x (g 32)) d.dmem)

/-- The buffer allocated. -/
def P368 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ g 36 ≠ 0 ∧ (g 36).toNat % 8 = 0 ∧ PadSt x g d.dmem ∧ RtNow x ((g 36, 40) :: padBs x (g 32)) d.dmem

/-- The slots' `Vec` freed. -/
def P416 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ g 36 ≠ 0 ∧ (g 36).toNat % 8 = 0 ∧ PadSt x g d.dmem ∧ RtFin x ((g 36, 40) :: padBs x (g 32)) d.dmem

omit [Host] in
/-- The padding survives a write off its block. -/
theorem PadSt.keep {d d' : DataMem} (h : PadSt x g d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : x.written < x.nB → ∀ p, InRange (g 32) 2560000 p → ¬ W p) : PadSt x g d' :=
  ⟨fun hw ↦ have h := h.1 hw; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.keep hs (hW hw)⟩, h.2⟩

omit [Host] in
theorem padBs_mem (hw : x.written < x.nB) {b : BitVec 64} : (b, 2560000) ∈ padBs x b := by
  unfold padBs; rw [ite_eq_left hw]; exact List.mem_singleton_self _

/-- **The `Vec<Extent>`'s buffer.** -/
theorem t362_step (hp : Placed code k) (hx : Ok x) (hms : MallocSpec x.rt x.S')
    (hA : At2 k x.m0 224 x.Out Hn t362 (P362 x) g st (rtRel x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 224 x.Out Hn t366 (P366 x) g' st' (rtRel x.own)) st := by
  obtain ⟨⟨hB, h30, hdf⟩, hpad, hrt⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v362 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hl := hx.leaf5 hA rfl hB hm (lim := LF) (by decide) chk_362.1
  have hr := rsp_call (.inl rfl) hB hm chk_362.2.1
  have hrdi : (reg st1.data .rdi).toNat = 40 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ chk_362.2.2.1]; rfl
  have hrt1 := hrt.leaf (hm.kept_ro hA.wf) hl
  have hpad1 := hpad.keep hl fun hw p hp hc ↦
    hc.notNew ((hrt.block (padBs_mem hw) hp).imp_left .inl)
  obtain ⟨σ, hpre, hmiss, hpost⟩ := hx.mallocEff hA rfl hB hm hr hrt1
  refine (At2.call hA hm hpc (B := t366) (hms σ) ⟨hpre, by rw [hrdi]; decide,
      .of_sub hx.align hr (by decide) (hm.df.trans hdf)⟩ rfl (σ := [])
    (res := [(.rax, 36)]) (resM := []) (p := 5) (lim := LF) (clim := []) (cp := [])
    (Rc := Rc x σ (fun _ ↦ False) st1.data) chk_362.2.2.2 fun st2 ⟨hal, hdf2⟩ ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
  obtain ⟨heff, hso, hres⟩ := hpost st2 hal
  have hB' : BaseG x (gC [] [(.rax, 36)] [] (t362.envAt k g st.data) st2.data) := hB.congr fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
    frameAlign_ok hx (.inl rfl) rfl hB',
    fun a h ↦ (covered_cov (gC_gok [] [(.rax, 36)] [] (t362.envAt k g st.data) st2.data) rfl
      (H' := Hn (gC [] [(.rax, 36)] [] (t362.envAt k g st.data) st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h), ⟨hB', h30, hdf2⟩, fun h36 ↦ ?_⟩
  obtain ⟨-, hal8, h⟩ := hres.resolve_left fun h ↦ h36 h.1
  rw [hrdi] at hal8 h
  exact ⟨aligned8 hal8 (by decide), hpad1.keep hso fun hw ↦ hmiss (padBs_mem hw), h⟩

/-- **The buffer's own region**, or the failed allocation's stop. -/
theorem t366_step (hp : Placed code k) (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn t366 (P366 x) g st (rtRel x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k x.m0 224 x.Out Hn t368 (P368 x) g' st' (rtRel x.own)) st := by
  obtain ⟨⟨hB, h30, hdf⟩, h⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v366 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hA rfl hm chk_366.1 (stop_487 hp) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h36 : g 36 ≠ 0 := fun h0 ↦ by
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 36) (.var 36)) (.lit 0)).eval
        (t366.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.and_self] at h
    exact beq_eq_false_iff_ne.mp h h0
  obtain ⟨hal8, hpad, hrt⟩ := h h36
  have hl := hx.leaf5 hA rfl hB hm (lim := []) (by decide) chk_366.2.1
  have hrt1 := hrt.leaf (hm.kept_ro hA.wf) hl
  obtain ⟨hbM, hbW, -⟩ := hrt1.blockAt List.mem_cons_self
  refine .done _ (.inr ⟨_, hA.next hm hpc (B := t368) (σ := []) (p := 5) (lim := []) chk_366.2.2
    (fresh2_new rfl (by decide) (b := g 36) (n := 40) rfl hbM hbW (fun r2 b2 n2 hne hb2 _ ↦ ?_) fun i hi ↦ ?_)
    (fun q hq ↦ by cases hq) (frameAlign_ok hx (.inr rfl) rfl hB)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h))
    ⟨⟨hB, h30, hm.df.trans hdf⟩, h36, hal8, hpad.keep hl fun hw p hp hc ↦
      hc.notNew ((hrt.block (List.mem_cons_of_mem _ (padBs_mem hw)) hp).imp_left .inl), hrt1⟩⟩)
  · have hr5 : r2 < 5 := by
      rcases regions_rs (.inr rfl) hb2 with h | h | h | h | h | h <;> omega
    have hn2 : 0 < n2 := by rcases regions_rs (.inr rfl) hb2 with h | h | h | h | h | h <;> omega
    refine apart_of_ne (by decide) hn2 fun i hi j hj e ↦ ?_
    have hc := hx.regionClean (.inr rfl) hB hr5 hb2 hj
    rcases hrt1.block List.mem_cons_self (Tramp.Run.inRange_add (a := g 36) hi) with h | h
    · exact hc.1 (.inl (e ▸ h))
    · exact not_unm hc.2.1 (e ▸ h)
  · rcases hrt1.block List.mem_cons_self (Tramp.Run.inRange_add (a := g 36) hi) with h | h
    · exact .inl (.inr (.inl h))
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- One of the function's blocks and the slots' `Vec` are apart. -/
theorem Ok.svApart (hx : Ok x) (h0 : 0 < x.written) {bs : List (BitVec 64 × Nat)} {d : DataMem}
    (h : RtNow x bs d) {b : BitVec 64 × Nat} (hb : b ∈ bs) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬ InRange x.sv (16 * x.written) p := by
  obtain ⟨σ, hrt, -, hl, -⟩ := h
  have hd := hrt.2.1.2.1
  unfold LiveDisjoint at hd
  rw [hl] at hd
  have hap := (List.pairwise_append.mp hd).2.2 b hb _ (hx.svLive h0)
  have m1 := hrt.2.1.2.2 b (by rw [hl]; exact List.mem_append_left _ hb)
  have m2 := hrt.2.1.2.2 _ (by rw [hl]; exact List.mem_append_right _ (hx.svLive h0))
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact Tramp.Round.not_inRange_apart (Or.symm hap) m2.2.1 m1.2.1 hj

/-- **The `Witness` written**, the slots' `Vec` freed if there is one. -/
theorem t368_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S')
    (hA : At2 k x.m0 224 x.Out Hn t368 (P368 x) g st (rtRel x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 224 x.Out Hn t416 (P416 x) g' st' (rtRel x.own)) st := by
  obtain ⟨⟨hB, h30, hdf⟩, h36, hal8, hpad, hrt⟩ := hA.p
  have h25 := hB.2.2.2.1
  have h27 := hB.2.2.2.2.2.1
  have h29 := hB.2.2.2.2.2.2.2
  have h29' : (Sym.var 29).eval (t368.envAt k g st.data) = BitVec.ofNat 64 x.written := h29
  have h30' : (Sym.var 30).eval (t368.envAt k g st.data) = BitVec.ofNat 64 x.nB := h30
  have hbl := blocksW_eval (env := t368.envAt k g st.data) h25 hx.nLog60
  have hw64 := hx.written_lt
  have hv27 : (SBool.cmp .eq .W64 (.var 27) (.lit 0)).eval (t368.envAt k g st.data) = decide (x.written = 0) :=
    eq_eval h27 rfl hw64 (by decide)
  -- the runtime and the padding after the walk's writes
  have after : ∀ {S : SState} {st1 : MachineState}, Match (t368.envAt k g st.data) S st1.data →
      writesWithin S LW = true → RtNow x ((g 36, 40) :: padBs x (g 32)) st1.data.dmem ∧ PadSt x g st1.data.dmem :=
    fun {S st1} hm hw ↦ by
      have hl := hx.leaf hA (.inr rfl) hB hm (lim := LW) (by decide) hw
      refine ⟨Tramp.RtNow.frameBs hrt (tls0 _ _) (hm.kept_ro hA.wf) hl fun p h ↦ ?_, hpad.keep hl fun hw p hp h ↦ ?_⟩
      · exact h.imp (fun h ↦ h.offRt) fun h ↦ ⟨_, List.mem_cons_self, h.2⟩
      · rcases h with h | h
        · exact h.notNew ((hrt.block (List.mem_cons_of_mem _ (padBs_mem hw)) hp).imp_left .inl)
        · have hap := hrt.apart2 (padBs_mem hw)
          have a1 := hrt.blockAt List.mem_cons_self
          have a2 := hrt.blockAt (List.mem_cons_of_mem _ (padBs_mem (b := g 32) hw))
          obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
          exact Tramp.Round.not_inRange_apart hap a1.2.1 a2.2.1 hj h.2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v368 ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (hc.1.symm.trans (ja_false h29 h29 hw64 (Nat.le_refl _))) (by decide)
  · exact absurd (hc.1.symm.trans (ja_false h29 hbl hx.nB_lt hx.writtenLe)) (by decide)
  · refine absurd (hc.1.symm.trans (orb_false (p := .cmp .eq .W64 (.var 29) blocksW)
      (q := .cmp .ult .W64 (.var 29) (.var 30)) ?_)) (by decide)
    rw [Bool.or_eq_true, eq_eval h29' hbl hw64 hx.nB_lt, ult_eval h29' h30' hw64 hx.nB_lt, decide_eq_true_eq,
      decide_eq_true_eq]
    exact (Nat.lt_or_eq_of_le hx.writtenLe).symm
  · -- no slots' `Vec`
    have h0 : x.written = 0 := of_decide_eq_true (hv27.symm.trans hc.1)
    obtain ⟨hrt1, hpad1⟩ := after hm chk_368.1
    refine .done _ ⟨_, hA.next hm hpc (B := t416) (σ := []) (p := 6) (lim := LW) chk_368.2.1
      (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx (.inr rfl) rfl hB)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h))
      ⟨⟨hB, h30, hm.df.trans hdf⟩, h36, hal8, hpad1, ?_⟩⟩
    obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh, hthr⟩ := hrt1
    exact ⟨σ, hrtσ, by rw [ite_eq_right (by omega)]; exact hlive, fun p h ↦ (hown p h).imp_left .inl, hborn, hh, hthr⟩
  · -- the slots' `Vec` freed
    have h0 : 0 < x.written := Nat.pos_of_ne_zero fun h ↦ by
      have := hv27.symm.trans hc.1
      rw [decide_eq_true h] at this; cases this
    obtain ⟨-, -, hw, hrsp, hrdi, hok⟩ := chk_368
    obtain ⟨hrt1, hpad1⟩ := after hm hw
    have hr := rsp_call (.inr rfl) hB hm hrsp
    have hrdi : reg st1.data .rdi = x.sv := (hm.regs .rdi _ hrdi).trans hB.2.2.2.2.2.2.1
    have hk0 := hA.kept.trans (hm.kept_ro hA.wf)
    have hsvN := fun {b} (hb : b ∈ (g 36, 40) :: padBs x (g 32)) {p} ↦ hx.svApart h0 hrt1 hb (p := p)
    obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh, hthr⟩ := id hrt1
    have hsv : (x.sv, 16 * x.written) ∈ σ.live := by rw [hlive]; exact List.mem_append_right _ (hx.svLive h0)
    have hsv0 : x.sv ≠ 0 := (hrtσ.2.1.2.2 _ hsv).2.2.1
    have hpre : FreePre x.rt x.S' σ (16 * x.written) st1.data :=
      freePre_live (hx.rtPre hr hk0.off hrtσ hown)
        (by rw [show st1.data.regs.get64 .rdi = _ from hrdi]; exact hsv) fun i hi h ↦ by
          rw [show st1.data.regs.get64 .rdi = _ from hrdi] at h
          exact (hx.stackClean (hx.calleeRet hr h)).1 (.inr (Tramp.Run.inRange_add hi))
    have hmiss := fun {b} (hb : b ∈ (g 36, 40) :: padBs x (g 32)) {p} (hp : InRange b.1 b.2 p) ↦
      hx.blockNotRc hrtσ hlive hrt1 hr hb hp (hsvN hb hp)
    have ho := out_of_own hown
    refine (At2.call hA hm hpc (B := t416) (hfs σ _) ⟨hpre, .of_sub hx.align hr (by decide) (hm.df.trans hdf)⟩ rfl (σ := [])
      (res := []) (resM := []) (p := 6) (lim := LW) (clim := []) (cp := [])
      (Rc := Rc x σ (InRange x.sv (16 * x.written)) st1.data) hok fun st2 ⟨hfp, hdf2⟩ ↦ ?_).mono
      fun st2 h ↦ ⟨_, h⟩
    obtain ⟨σ', ⟨hz, -⟩ | ⟨-, hrp, hl'⟩, hhk⟩ := hfp
    · exact absurd (hrdi.symm.trans hz) hsv0
    rw [hrdi] at hrp hl'
    have hnone : ∀ p, (st1.data.dmem.get? p).isNone → x.own p ∨ Unm x.m0 p := fun p h ↦ hk0.isNoneRt h
    have reg5 : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (t368.envAt k g st.data).regions[r]? = some (b, n) →
        ∀ i < n, ¬ (σ.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data x.S' (b + BitVec.ofNat 64 i) ∨
          InRange x.sv (16 * x.written) (b + BitVec.ofNat 64 i)) := fun {r b n} hb i hi ↦ by
      by_cases h5 : r < 5
      · obtain ⟨h1, h2, h3⟩ := hx.regionClean (c := t368) (.inr rfl) hB h5 hb hi
        rintro (h | h | h)
        · exact (hown _ h).elim (fun h ↦ h1 (.inl h)) (not_unm h2)
        · exact h3 (hx.calleeStack hr h)
        · exact h1 (.inr h)
      · rcases regions_rs (c := t368) (.inr rfl) hb with h | h | h | h | h | ⟨-, rfl, rfl, -⟩ <;> try omega
        have hn := hmiss List.mem_cons_self (Tramp.Run.inRange_add (a := g 36) hi)
        rintro (h | h | h)
        · exact hn (.inl h)
        · exact hn (.inr (.inl h))
        · exact hn (.inr (.inr (.inl h)))
    refine ⟨CallEff.of_rt_free hrp hk0 ho.1 ho.2 (fun a h ↦ .inl (.inl (hx.calleeStack hr h)))
        (fun a h ↦ .inl (.inr h)) (fun r b n hb i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hb i hi))
        (fun r b n hb i hi ↦ reg5 hb i hi),
      (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
      frameAlign_ok hx (.inr rfl) rfl hB,
      fun a h ↦ (covered_cov (gC_gok [] [] [] (t368.envAt k g st.data) st2.data) rfl
        (H' := Hn (gC [] [] [] (t368.envAt k g st.data) st2.data)) (fun a h ↦ h) a h).elim .inl
          fun h ↦ .inr (.inl h),
      ⟨⟨hB, h30, hdf2⟩, h36, hal8, hpad1.keep hrp.frame fun hw p hp ↦
        hmiss (List.mem_cons_of_mem _ (padBs_mem hw)) hp, σ', hrp.rtAt, ?_, fun p h ↦ ?_, hborn,
        fun q hq hu ↦ hhk q hq (hh q hq hu), hrp.threads.1.trans hthr.1, hrp.threads.2.trans hthr.2⟩⟩
    · rw [hl', hlive]; exact (ite_eq_left h0).symm
    · rcases hrp.owns p h with h | h | h
      · exact (hown p h).imp_left .inl
      · exact hnone p h
      · exact .inl (.inr h)

/-- **The return** of the part after the tasks: the `Vec<Extent>`'s buffer at `vp`, the padding's at `pad`; the
`Witness`'s words at the result and the extent's in the buffer; the padding's words the model's; `IN_TASK` clear; the
runtime with the slots' `Vec` freed and the two buffers live; the callee-saved registers and the data memory but the
runtime's kept; memory changed only on the stack, in the runtime's memory, where there was none, in the result and in
`IN_TASK`. -/
def TailPost (x : Ctx) (m' : MachineData) : Prop :=
  ∃ vp pad : BitVec 64, RtFin x ((vp, 40) :: padBs x pad) m'.dmem ∧ m'.df = false ∧
    SavedRel (rtRel x.own) x.m0 m' ∧
    SameOutside x.m0.dmem m'.dmem (fun p ↦ scratch x.m0 x.S p ∨ x.own p ∨ Unm x.m0 p ∨ InRange x.res 88 p ∨
      InRange x.it 1 p) ∧
    WordAt m'.dmem x.it 1 0 ∧ vp ≠ 0 ∧ vp.toNat % 8 = 0 ∧
    (∀ q ∈ [(0, 1), (8, vp.toNat), (16, 1), (24, if x.written < x.nB then 320000 else 2 ^ 64 - 1),
      (32, pad.toNat), (40, 320000), (48, x.written), (56, 1), (64, x.nLog), (72, x.depth), (80, x.written)],
      WordAt m'.dmem (x.res + BitVec.ofNat 64 q.1) 8 q.2) ∧
    (∀ q ∈ [(0, 320000 * x.written), (8, x.ext.toNat), (16, 320000 * x.written), (24, 0), (32, x.written)],
      WordAt m'.dmem (vp + BitVec.ofNat 64 q.1) 8 q.2) ∧
    (x.written < x.nB → pad ≠ 0 ∧ pad.toNat % 8 = 0 ∧ PadDone x.depth pad m'.dmem)

theorem t416_exit (hp : Placed code k) (hx : Ok x)
    (hA : At2 k x.m0 224 x.Out Hn t416 (P416 x) g st (rtRel x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      TailPost x st'.data) st := by
  obtain ⟨⟨hB, h30, hdf⟩, h36, hal8, hpad, hrt⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v416 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := []) chk_416.1
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf chk_416.2
  have bs : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (t416.regions g)[r]? = some (b, n) →
      (t416.envAt k g st.data).base r = b := fun h ↦ Env.base_eq (env := t416.envAt k g st.data) h
  have e1 : (t416.envAt k g st.data).base 1 = x.res := (bs (n := 88) rfl).trans hB.1.2.1
  have e2 : (t416.envAt k g st.data).base 2 = x.it := (bs (n := 1) rfl).trans hB.1.2.2.1
  have e5 : (t416.envAt k g st.data).base 5 = g 36 := bs (n := 40) rfl
  -- a word the cut knows
  have w : ∀ {r o v : Nat} {s : Sym} {b : BitVec 64}, (⟨r, o, 8, s⟩ : Write) ∈ t416.words →
      (t416.envAt k g st.data).base r = b → (s.eval (t416.envAt k g st.data)).toNat = v →
      WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 v := fun hw hb hv ↦ by
    have := wordAt_of_known (d := st.data.dmem) fun i hi ↦ hA.m.known _ hw i hi
    rw [hd, ← hb, ← hv]; exact this
  have num : ∀ {j n : Nat}, g j = BitVec.ofNat 64 n → n < 2 ^ 64 →
      ((Sym.var j).eval (t416.envAt k g st.data)).toNat = n := fun h hn ↦ by
    show (g _).toNat = _
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  obtain ⟨-, h23, h24, h25, h26, h27, -, h29⟩ := hB
  have hw64 := hx.written_lt
  have hd24 := Nat.le_of_dvd (by decide) hx.depthDvd
  have hnl := hx.nLog60
  have n23 := num h23 hx.extLt
  have n25 := num h25 (by omega)
  have n26 := num h26 (by omega)
  have n29 := num h29 hw64
  have n31 : ((Sym.var 31).eval (t416.envAt k g st.data)).toNat =
      if x.written < x.nB then 320000 else 2 ^ 64 - 1 := by
    show (g 31).toNat = _
    split
    · next h => rw [(hpad.1 h).1]; rfl
    · next h => rw [hpad.2 h]; rfl
  refine .done _ ⟨h1, h2, g 36, g 32, by rw [hd]; exact hrt, hm.df.trans hdf, h3, h4.mono fun q h ↦ ?_, ?_, h36, hal8,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun h ↦ ⟨(hpad.1 h).2.1, (hpad.1 h).2.2.1, by rw [hd]; exact (hpad.1 h).2.2.2⟩⟩
  · rcases h with h | h | h | h
    · rcases hx.limCases (c := t416) (.inr rfl) hA.p.1.1 (by decide) h with h | h | h | ⟨-, h⟩
      · exact .inl h
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
      · -- the `Vec`'s buffer, handed out
        obtain ⟨σ', -, -, -, hborn, -⟩ := hrt
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
        exact (hborn _ List.mem_cons_self j hj).elim (fun h ↦ .inr (.inl (.inl h))) fun h ↦ .inr (.inr (.inl h))
    · exact h.elim
    · exact h.elim (fun h ↦ .inl (outLow h).1) fun h ↦ .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have := hA.m.known itW (by decide) i hi
    rw [show itW.r = 2 from rfl, e2] at this
    obtain rfl : i = 0 := by omega
    rw [hd]
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w (r := 1) (o := 0) (s := .lit 1) (by decide) e1 rfl
    · refine w (r := 1) (o := 8) (s := .ptr 5 0) (by decide) e1 ?_
      show ((t416.envAt k g st.data).base 5 + BitVec.ofInt 64 0).toNat = _
      rw [e5, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact w (r := 1) (o := 16) (s := .lit 1) (by decide) e1 rfl
    · exact w (r := 1) (o := 24) (s := .var 31) (by decide) e1 n31
    · exact w (r := 1) (o := 32) (s := .var 32) (by decide) e1 rfl
    · exact w (r := 1) (o := 40) (s := .lit 320000) (by decide) e1 rfl
    · exact w (r := 1) (o := 48) (s := .var 29) (by decide) e1 n29
    · exact w (r := 1) (o := 56) (s := .lit 1) (by decide) e1 rfl
    · exact w (r := 1) (o := 64) (s := .var 25) (by decide) e1 n25
    · exact w (r := 1) (o := 72) (s := .var 26) (by decide) e1 n26
    · exact w (r := 1) (o := 80) (s := .var 29) (by decide) e1 n29
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact w (r := 5) (o := 0) (s := .var 23) (by decide) e5 n23
    · exact w (r := 5) (o := 8) (s := .var 24) (by decide) e5 (congrArg BitVec.toNat h24)
    · exact w (r := 5) (o := 16) (s := .var 23) (by decide) e5 n23
    · exact w (r := 5) (o := 24) (s := .lit 0) (by decide) e5 rfl
    · exact w (r := 5) (o := 32) (s := .var 29) (by decide) e5 n29

end

end

end ProverAsm.Witness.X64.FromCommitted.Tail
