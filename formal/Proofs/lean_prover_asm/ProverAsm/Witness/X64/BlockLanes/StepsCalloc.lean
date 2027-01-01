module

public import ProverAsm.Witness.X64.BlockLanes.StepsAlloc
public import ProverAsm.Witness.X64.Tramp.Run.Slice
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: the buffer allocated, the state and `u`

- `c36_step`: a failed `malloc` ends in a stop entry, else `.LBB207_5` (`c39`);
- `c39_step`, `c49_step`: `calloc` of the state, then of `u`; a failure ends in a stop entry;
- `c56_step`: to the slice (`c62`), the state and `u` zeros.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add bufIs_zero)
open ProverAsm.Model.KeccakGkr.Witness (states)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- A register tested against zero (`testq %r, %r; je`), the branch not taken. -/
theorem ne_of_test {env : Env} {v : BitVec 64} {j : Nat} (hv : env.vars j = v)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = false) :
    v ≠ 0 := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
    BitVec.setWidth_eq, BitVec.and_self, hv] at h
  intro h0; rw [h0] at h; exact absurd h (by decide)

/-- **After `malloc`, the failure with its answer**: a failure (RAX, ghost 22, `0`) ends in a stop entry, else
`.LBB207_5`. -/
theorem c36_stepR (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c36 x.tag) (P36 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ (FailStop st' ∧ g 22 = 0 ∧ Reaches st st') ∨
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c39 x.tag) (P39 x) g' st' (rtRel x.σ0.own)) st := by
  obtain ⟨⟨hB, h25, hdf⟩, hrt⟩ := hA.p
  have h21 := hB.2.2.2.2.2.2
  obtain ⟨S0, S1, hw, chk_36⟩ := walk_36 x.tag
  refine At2.walkReach hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ hr ↦ (eventually_reaches (stop_leaf (hrt.resolve_right fun h ↦ h.1 (eq_of_test rfl hc.1)).2.2 hp hA rfl hm chk_36.1 (by decide) hpc)).mono
      fun _ ⟨h, hr'⟩ ↦ .inl ⟨h, eq_of_test rfl hc.1, hr.trans hr'⟩, fun st' ⟨hm, hc, hpc⟩ _ ↦ ?_, trivial⟩
  have h22 : g 22 ≠ 0 := ne_of_test rfl hc.1
  obtain ⟨h8, hrt0⟩ : (g 22).toNat % 8 = 0 ∧ RtNow x [(g 22, 8 * x.len)] st.data.dmem := by
    rcases hrt with ⟨h0, -⟩ | ⟨-, h8, h⟩
    · exact absurd h0 h22
    · exact ⟨h8, h⟩
  have hW := hm.sameOutside_within hA.wf (lim := L6') chk_36.2.1
  exact .done _ (.inr ⟨_, hA.next hm hpc (B := c39 x.tag) (σ := []) (p := 7) (lim := L6') chk_36.2.2
    (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h))
    ⟨⟨⟨hB, h25, hm.df.trans hdf⟩, h22, h8⟩, rtNow_leaf hx rfl h21 hA hm hW hrt0⟩⟩)

/-- **After `malloc`**: a failure ends in a stop entry, else `.LBB207_5`. -/
theorem c36_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c36 x.tag) (P36 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop st' ∨
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c39 x.tag) (P39 x) g' st' (rtRel x.σ0.own)) st :=
  (c36_stepR hp hx hA).mono fun _ h ↦ h.imp_left (·.1)

omit [Host] in
/-- No workers' scratch cells. -/
theorem noCell {S : Nat} {m : MachineData} : ∀ i < 0, ∀ p,
    InRange (scratchCell ((fun _ ↦ (0 : BitVec 64)) i) 0) scratchCellBytes p → ¬ scratch m S p :=
  fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- **`calloc(102400, 1)` from a cut** with the function's blocks `bs` live: the runtime after the
call, with the new block on top if it did not fail, zeros, and what the call did. -/
theorem calloc_eff (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState} {S : SState}
    (hA : At2 k x.m0 48 x.Out (Hs x) A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs) (hborn : A.born = [])
    (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hr : rspOf st1.data = x.fr - 8#64) {σ : RtState} {bs : List (BitVec 64 × Nat)}
    (hlive : σ.live = bs ++ x.σ0.live) (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    (hborn' : ∀ b ∈ bs, ∀ i < b.2,
      x.σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm x.m0 (b.1 + BitVec.ofNat 64 i))
    (hh : ∀ q, InHole q → Unm x.m0 q → (st1.data.dmem.get? q).isNone) (hthr : SameThreads x.σ0 σ)
    (hrdi : reg st1.data .rdi = 102400#64) (hrsi : reg st1.data .rsi = 1#64)
    (hpost : CallocPost x.rt x.S' σ st1.data st2.data Host.refuses) {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p []
        (fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ (fun _ : BitVec 64 ↦ False) a ∨
          (st1.data.dmem.get? a).isNone) st1.data st2.data (rtRel x.σ0.own) ∧
      SameOutside st1.data.dmem st2.data.dmem (fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨
          (fun _ : BitVec 64 ↦ False) a ∨ (st1.data.dmem.get? a).isNone) ∧
      ((reg st2.data .rax = 0 ∧ RtNow x bs st2.data.dmem ∧ Host.refuses) ∨
        (reg st2.data .rax ≠ 0 ∧ RtNow x ((reg st2.data .rax, stateBytes) :: bs) st2.data.dmem ∧
          BytesAt st2.data.dmem (reg st2.data .rax) (List.replicate stateBytes 0))) := by
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
  obtain ⟨σ', hrp, hres⟩ := ProverAsm.Witness.X64.Tramp.RtNow.calloc (tls0 _ _) (tls0 _ _) hlive
    hown hthr hborn' hk1 hh noCell hpost
  have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = stateBytes := by
    rw [hrdi, hrsi]; rfl
  refine ⟨hx.callEff hA hrs hborn hB hm hr hrp.2.2.2.1 hrp.1.1 (rtKept hown hrp.1.2)
    fun a h ↦ rtFoot hown (G := fun _ ↦ False) (fun _ h ↦ h.elim) h, hrp.2.2.2.1, ?_⟩
  rw [hn] at hres
  rcases hres with ⟨h0, h⟩ | ⟨h0, -, -, hz, h⟩
  · exact .inl ⟨h0, h⟩
  · exact .inr ⟨h0, h, hz⟩

/-- **The state's `calloc`, the call kept**: it returns at `c49` with RAX its answer (ghost 23). -/
theorem c39_stepR (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c39 x.tag) (P39 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hs x) (c49 x.tag) (P49 x) g' st' (rtRel x.σ0.own) ∧
        CallAnswered "calloc" st st' (g' 23)) st := by
  obtain ⟨⟨⟨hB, h25, hdf⟩, h22, h8⟩, hrt⟩ := hA.p
  have h21 := hB.2.2.2.2.2.2
  obtain ⟨S0, hw, chk_39⟩ := walk_39 x.tag
  refine At2.walkReach hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ hr1 ↦ ?_, trivial⟩
  let env := (c39 x.tag).envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := L6') chk_39.1
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hrt1 := rtNow_leaf hx rfl h21 hA hm hW hrt
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_39.2.1).trans h21
  obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh1, hthr⟩ := hrt1
  refine (eventually_reaches (At2.call hA hm hpc (B := c49 x.tag) (hcs σ) ⟨hx.rtPre hr hk1 hrtσ hown,
    by rw [show reg st1.data .rdi = 102400#64 from hm.regs .rdi _ chk_39.2.2.1,
      show reg st1.data .rsi = 1#64 from hm.regs .rsi _ chk_39.2.2.2.1]; decide,
      .of (by have := hx.fr_toNat; rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega) (hm.df.trans hdf)⟩
    rfl (σ := []) (res := [(.rax, 23)]) (resM := []) (p := 7) (lim := L6') (clim := [])
    (cp := []) (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨
      (fun _ : BitVec 64 ↦ False) a ∨ (st1.data.dmem.get? a).isNone) chk_39.2.2.2.2 fun st2 ⟨hpost,
          hdf2⟩ ↦ ?_)).mono fun st2 ⟨h, hr2⟩ ↦
      ⟨_, h, st1, hr1, hpc.1, hpc.2.trans h.pc.symm, hr2,
        by rw [rsp_cut h rfl rfl h.p.1.1.1.2.2.2.2.2.2, hr, BitVec.sub_add_cancel], h.m.regs .rax (.var 23) rfl⟩
  obtain ⟨heff, -, hres⟩ := calloc_eff hx hA rfl rfl hB hm hr hlive hown hborn hh1 hthr
    (hm.regs .rdi _ chk_39.2.2.1) (hm.regs .rsi _ chk_39.2.2.2.1) hpost
  have hB' : BaseG x (gC [] [(.rax, 23)] [] env st2.data) :=
    hB.congr fun j hj ↦ by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
    frameAlign_ok hx rfl rfl h21,
    fun a h ↦ (covered_cov (gC_gok [] [(.rax, 23)] [] env st2.data) rfl
      (H' := Hs x (gC [] [(.rax, 23)] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h), ⟨⟨⟨hB', h25, hdf2⟩, h22, h8⟩, hres⟩⟩

/-- **The state's `calloc`.** -/
theorem c39_step (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c39 x.tag) (P39 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hs x) (c49 x.tag) (P49 x) g' st' (rtRel x.σ0.own)) st :=
  (c39_stepR hp hx hcs hA).mono fun _ ⟨g', h, _⟩ ↦ ⟨g', h⟩

/-- **`u`'s `calloc`, the calls kept**: a failed state's allocation (RAX, ghost 23, `0`) ends in a stop entry; `u`'s
call returns at `c56` with RAX its answer (ghost 24). -/
theorem c49_stepR (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c49 x.tag) (P49 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ (FailStop st' ∧ g 23 = 0 ∧ Reaches st st') ∨
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c56 x.tag) (P56 x) g' st' (rtRel x.σ0.own) ∧
        CallAnswered "calloc" st st' (g' 24)) st := by
  obtain ⟨⟨⟨hB, h25, hdf⟩, h22, h8⟩, hrt⟩ := hA.p
  have h21 := hB.2.2.2.2.2.2
  obtain ⟨S0, S1, hw, chk_49⟩ := walk_49 x.tag
  refine At2.walkReach hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ hr ↦ (eventually_reaches (stop_leaf (hrt.resolve_right fun h ↦ h.1 (eq_of_test rfl hc.1)).2.2 hp hA rfl hm chk_49.1 (by decide) hpc)).mono
      fun _ ⟨h, hr'⟩ ↦ .inl ⟨h, eq_of_test rfl hc.1, hr.trans hr'⟩, fun st1 ⟨hm, hc, hpc⟩ hr1 ↦ ?_, trivial⟩
  let env := (c49 x.tag).envAt k g st.data
  have h23 : g 23 ≠ 0 := ne_of_test rfl hc.1
  obtain ⟨hrt0, hz⟩ : RtNow x [(g 23, stateBytes), (g 22, 8 * x.len)] st.data.dmem ∧
      BytesAt st.data.dmem (g 23) (List.replicate stateBytes 0) := by
    rcases hrt with ⟨h0, -⟩ | ⟨-, h, hz⟩
    · exact absurd h0 h23
    · exact ⟨h, hz⟩
  have hW := hm.sameOutside_within hA.wf (lim := L6') chk_49.2.1
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hrt1 := rtNow_leaf hx rfl h21 hA hm hW hrt0
  have hz1 := bytesAt_keep hz hW fun i hi ↦ hx.blockNotLeaf rfl h21 hrt0
    (b := (g 23, stateBytes)) List.mem_cons_self (Tramp.Run.inRange_add (by simpa using hi))
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_49.2.2.1).trans h21
  obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh1, hthr⟩ := id hrt1
  refine (eventually_reaches (At2.call hA hm hpc (B := c56 x.tag) (hcs σ) ⟨hx.rtPre hr hk1 hrtσ hown,
    by rw [show reg st1.data .rdi = 102400#64 from hm.regs .rdi _ chk_49.2.2.2.1,
      show reg st1.data .rsi = 1#64 from hm.regs .rsi _ chk_49.2.2.2.2.1]; decide,
      .of (by have := hx.fr_toNat; rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega) (hm.df.trans hdf)⟩
    rfl (σ := []) (res := [(.rax, 24)]) (resM := []) (p := 7) (lim := L6') (clim := [])
    (cp := []) (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨
      (fun _ : BitVec 64 ↦ False) a ∨ (st1.data.dmem.get? a).isNone) chk_49.2.2.2.2.2 fun st2 ⟨hpost,
          hdf2⟩ ↦ ?_)).mono fun st2 ⟨h, hr2⟩ ↦ .inr
      ⟨_, h, st1, hr1, hpc.1, hpc.2.trans h.pc.symm, hr2,
        by rw [rsp_cut h rfl rfl h.p.1.1.1.2.2.2.2.2.2, hr, BitVec.sub_add_cancel], h.m.regs .rax (.var 24) rfl⟩
  obtain ⟨heff, hframe, hres⟩ := calloc_eff hx hA rfl rfl hB hm hr hlive hown hborn hh1 hthr
    (hm.regs .rdi _ chk_49.2.2.2.1) (hm.regs .rsi _ chk_49.2.2.2.2.1) hpost
  have hz2 := bytesAt_keep hz1 hframe fun i hi ↦ hx.blockNotCall hrtσ hlive hborn hr
    (G := fun _ ↦ False) (b := (g 23, stateBytes)) List.mem_cons_self
    (Tramp.Run.inRange_add (by simpa using hi)) id
  have hB' : BaseG x (gC [] [(.rax, 24)] [] env st2.data) :=
    hB.congr fun j hj ↦ by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
    frameAlign_ok hx rfl rfl h21,
    fun a h ↦ (covered_cov (gC_gok [] [(.rax, 24)] [] env st2.data) rfl
      (H' := Hs x (gC [] [(.rax, 24)] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h), ⟨⟨⟨hB', h25, hdf2⟩, h22, h8⟩, h23, hz2, hres⟩⟩

/-- **`u`'s `calloc`**: a failed state's allocation ends in a stop entry. -/
theorem c49_step (hp : Placed code k) (hx : Ok x) (hcs : CallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c49 x.tag) (P49 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop st' ∨
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c56 x.tag) (P56 x) g' st' (rtRel x.σ0.own)) st :=
  (c49_stepR hp hx hcs hA).mono fun _ h ↦ h.imp (·.1) fun ⟨g', h, _⟩ ↦ ⟨g', h⟩

/-- **To the slice, the failure with its answer**: a failed `u`'s allocation (RAX, ghost 24, `0`) ends in a stop
entry; else the state and `u` are zeros, the model's state before its rounds. -/
theorem c56_stepR (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c56 x.tag) (P56 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ (FailStop st' ∧ g 24 = 0 ∧ Reaches st st') ∨
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c62 x.tag) (P62 x) g' st' (rtRel x.σ0.own)) st := by
  obtain ⟨⟨⟨hB, h25, hdf⟩, h22, h8⟩, h23, hz, hrt⟩ := hA.p
  have h21 := hB.2.2.2.2.2.2
  obtain ⟨S0, S1, hw, chk_56⟩ := walk_56 x.tag
  refine At2.walkReach hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ hr ↦ (eventually_reaches (stop_leaf (hrt.resolve_right fun h ↦ h.1 (eq_of_test rfl hc.1)).2.2 hp hA rfl hm chk_56.1 (by decide) hpc)).mono
      fun _ ⟨h, hr'⟩ ↦ .inl ⟨h, eq_of_test rfl hc.1, hr.trans hr'⟩, fun st' ⟨hm, hc, hpc⟩ _ ↦ ?_, trivial⟩
  have h24 : g 24 ≠ 0 := ne_of_test rfl hc.1
  obtain ⟨hrt0, hzu⟩ : Live x g st.data.dmem ∧
      BytesAt st.data.dmem (g 24) (List.replicate stateBytes 0) := by
    rcases hrt with ⟨h0, -⟩ | ⟨-, h, hz⟩
    · exact absurd h0 h24
    · exact ⟨h, hz⟩
  have hW := hm.sameOutside_within hA.wf (lim := L6') chk_56.2.1
  have keep : ∀ b, (b, stateBytes) ∈ [(g 24, stateBytes), (g 23, stateBytes), (g 22, 8 * x.len)] →
      BytesAt st.data.dmem b (List.replicate stateBytes 0) →
      BufIs st'.data.dmem b 12800 fun _ ↦ 0 := fun b hb h ↦
    bufIs_zero (bytesAt_keep h hW fun i hi ↦ hx.blockNotLeaf rfl h21 hrt0 hb
      (Tramp.Run.inRange_add (show i < stateBytes by rw [List.length_replicate] at hi; exact hi)))
  have e0 : (states #[] 0).1 = fun _ ↦ 0 := funext states_empty_zero
  let env := (c56 x.tag).envAt k g st.data
  have h27 : gOf σ62 env 27 = BitVec.ofNat 64 x.len := by
    show BinOp.apply .mul .W64 (g 25) (BitVec.ofNat 64 12800) = _
    rw [h25]
    have := q_le x
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Ctx.len]
    omega
  have hB' : BaseG x (gOf σ62 env) :=
    hB.congr fun j hj ↦ by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact .done _ (.inr ⟨_, hA.next hm hpc (B := c62 x.tag) (σ := σ62) (p := 7) (lim := L6') chk_56.2.2
    (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl h21)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h))
    ⟨⟨⟨⟨hB', h25, hm.df.trans hdf⟩, h22, h8⟩, h23, h24, h27, rtNow_leaf hx rfl h21 hA hm hW hrt0⟩,
      by rw [e0]; exact keep _ (List.mem_cons_of_mem _ List.mem_cons_self) hz,
      keep _ List.mem_cons_self hzu⟩⟩)

/-- **To the slice**: a failed `u`'s allocation ends in a stop entry; else the state and `u` are
zeros, the model's state before its rounds. -/
theorem c56_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c56 x.tag) (P56 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop st' ∨
      ∃ g', At2 k x.m0 48 x.Out (Hs x) (c62 x.tag) (P62 x) g' st' (rtRel x.σ0.own)) st :=
  (c56_stepR hp hx hA).mono fun _ h ↦ h.imp_left (·.1)

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
