import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WBlock

/-!
# `Classified.ev` on `x64ClsB` at the loop's register-only directives and its alignment padding

- `ev_toB`: `x64ClsB` is `x64ClsT` but for `ph`; a move's `Ev` on one is its `Ev` on the other where the two read
  the state it lands in alike (`Ev` reads `ph` of the landing state only). `phB_eq`: they read alike at a place
  outside the blocks.
- `keepTo`, `keep_free`: the places a register-only directive (`keepOk`) goes to; **decided**: each such directive
  is a block's step (`ev_blk`) or is outside the blocks, and so is each place it goes to. **`ev_keepB`**:
  `Classified.ev` there on `x64ClsB`, from `ev_keep`.
- **`ev_nop`**: the `align 16, 0x90` directives at a phase (54, 59, 150, 158, 188, 196: `nops`, decided). Where the
  layout gives one padding (`0 < size`), Kraken executes it as one step that changes nothing but the place, to the
  directive after it, whose facts are its own (`lk_steady`, `ux_steady`).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

/-! ## The tables -/

/-- **The places a register-only directive goes to**: the next one, its branch's label. -/
def keepTo (J : Nat) : List Nat := match opAt wCode J (init []) with
  | some (_, .fall) => [J + 1]
  | some (_, .jump l) => (labelIdx l).toList
  | some (_, .cond _ l) => (J + 1) :: (labelIdx l).toList
  | _ => []

/-- A block's step. -/
def blkStep (J : Nat) : Bool := wBlocks.any fun b ↦ b.e ≤ J && J < b.stop

/-- **Each register-only directive is a block's step, or it and the places it goes to are outside the blocks.** -/
theorem keep_free : ∀ J < wCode.length, keepOk J = true → blkStep J = true ∨
    blkAt J = none ∧ ∀ J' ∈ keepTo J, J' < wCode.length ∧ blkAt J' = none := by
  decide +kernel

/-- The alignment padding (`nop` fill) at a phase, read through facts, outside the blocks, before a place of the
loop outside the blocks. -/
def nops : List Nat := [54, 59, 150, 158, 188, 196]

theorem nops_ok : ∀ J ∈ nops, wCode[J]? = some (.align 16 (some 144)) ∧ (lk J).isF = true ∧ blkAt J = none ∧
    blkAt (J + 1) = none ∧ J + 1 < wCode.length := by decide +kernel

/-- A padding directive. -/
def isAlign (J : Nat) : Bool := match wCode[J]? with
  | some (.align _ _) => true
  | _ => false

/-- **The padding directives at a phase are exactly `nops`.** -/
theorem nops_all : ∀ J < wCode.length, (lk J).ph = true → isAlign J = true → nops.contains J = true := by
  decide +kernel

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-! ## `x64ClsT` to `x64ClsB` -/

/-- **`x64ClsB` reads a place outside the blocks as `x64ClsT`.** -/
theorem phB_eq (hp : Placed wCode k) {J : Nat} (hJ : J < wCode.length) {l : MachineState}
    (hpc : l.pc = Host.addrOf (k + J)) (hb : blkAt J = none) :
    (x64ClsB L k m0 Rx O).ph l = (x64ClsT L k m0 Rx O).ph l := by
  have h1 := (ph_atB (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJ hpc).1
  have h2 := (ph_atT (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJ hpc).1
  simp only [hb] at h1
  rw [h1, h2]

theorem clsB_rem : (x64ClsB L k m0 Rx O).rem = (x64ClsT L k m0 Rx O).rem := by simp only [x64ClsB]
theorem clsB_wk : (x64ClsB L k m0 Rx O).wk = (x64ClsT L k m0 Rx O).wk := by simp only [x64ClsB]

/-- **A move's `Ev` on `x64ClsT` is its `Ev` on `x64ClsB`** where the two read the state it lands in alike (`Ev`
reads `ph` of the landing state only). -/
theorem ev_toB {P : Gen.Site} {p : Ph} {s l : MachineState} {m : DataMem} {es : List Ent}
    (hl : (x64ClsB L k m0 Rx O).ph l = (x64ClsT L k m0 Rx O).ph l)
    (h : Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsT L k m0 Rx O) P p s m l es) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  cases p <;> simp only [Gen.Ev, Gen.Keep, hl, clsB_rem, clsB_wk] at h ⊢ <;> exact h

/-- `SmAg` on `x64ClsB` is `SmAg` on `x64ClsT` where they read the state alike. -/
theorem smAg_toT {tb : BitVec 64} {m : DataMem} {s : MachineState}
    (hs : (x64ClsB L k m0 Rx O).ph s = (x64ClsT L k m0 Rx O).ph s)
    (h : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s) : Gen.SmAg x64Rd (x64ClsT L k m0 Rx O) tb m s := by
  obtain ⟨h1, h2⟩ := h
  rw [hs] at h1
  unfold x64ClsB at h1 h2
  exact ⟨h1, h2⟩

omit [Host] in
theorem keepOk_lt {J : Nat} (h : keepOk J = true) : J < wCode.length := by
  by_contra hn
  have e : opAt wCode J (init []) = none := by simp [opAt, List.getElem?_eq_none (Nat.le_of_not_lt hn)]
  simp [keepOk, e] at h

/-- **A register-only directive goes to one of `keepTo`.** -/
theorem keep_pc (hp : Placed wCode k) {J : Nat} (hJ : keepOk J = true) {tb : BitVec 64} {g g' : G}
    {s l : MachineState} {m : DataMem} {es : List Ent} (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc)
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) : ∃ J' ∈ keepTo J, l.pc = Host.addrOf (k + J') := by
  simp only [keepOk, Bool.and_eq_true] at hJ
  obtain ⟨-, hJ⟩ := hJ
  unfold keepTo
  split at hJ
  · rename_i S' hq
    obtain ⟨-, hpcl, -, -⟩ := reg_moves hp hq (fun _ h ↦ by cases h) hpc hnl hmv
    simp only [hq, List.mem_singleton, exists_eq_left]
    exact hpcl
  · rename_i S' l0 hq
    split at hJ
    · rename_i J' hl
      obtain ⟨-, hpcl, -, -⟩ := reg_moves hp hq (fun _ h ↦ by cases h) hpc hnl hmv
      rw [hq]
      exact ⟨J', by simp [hl], hpcl.trans (Placed.label hp (labelIdx_spec hl))⟩
    · cases hJ
  · rename_i S' c l0 hq
    split at hJ
    · rename_i J' hl
      obtain ⟨-, hpcl, -, -⟩ := reg_moves hp hq (fun _ h ↦ by cases h) hpc hnl hmv
      rw [hq]
      simp only [PcOk] at hpcl
      split at hpcl
      · exact ⟨J', by simp [hl], hpcl.trans (Placed.label hp (labelIdx_spec hl))⟩
      · exact ⟨J + 1, by simp, hpcl⟩
    · cases hJ
  · cases hJ

/-- **`Classified.ev` at every register-only directive not a block's step** (`keepOk`, `keep_free`), on `x64ClsB`. -/
theorem ev_keepB (hp : Placed wCode k) {J : Nat} (hJ : keepOk J = true) (hbs : blkStep J = false) {P : Gen.Site}
    {tb : BitVec 64} {g g' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s) (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  have hJl := keepOk_lt hJ
  obtain ⟨hb, hfree⟩ := (keep_free J hJl hJ).resolve_left (by rw [hbs]; decide)
  have hs := phB_eq (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJl hpc hb
  have hev := ev_keep (P := P) hp hJ hpc hnl (hs ▸ hph) (smAg_toT hs hsm) hmv
  obtain ⟨J', hJ', hpcl⟩ := keep_pc hp hJ hpc hnl hmv
  obtain ⟨hJ'l, hbl⟩ := hfree J' hJ'
  exact ev_toB (phB_eq hp hJ'l hpcl hbl) hev

/-! ## The alignment padding -/

omit [Host] in
theorem instrAt_align {J a : Nat} {p : Option Nat} (h : wCode[J]? = some (.align a p)) : instrAt wCode J = false := by
  simp [instrAt, h]

/-- **A padding directive, where the layout gives it bytes, is one step to the next directive**, memory and
registers as they were. -/
theorem align_step (hp : Placed wCode k) {J : Nat} (hJ : wCode[J]? = some (.align 16 (some 144)))
    (hz : 0 < Host.layout.size (k + J)) (d : MachineData) :
    step1Acc (fun _ ↦ False) (fun _ ↦ False) Host.exe ⟨d, Host.addrOf (k + J)⟩
      (fun st ↦ st = ⟨d, Host.addrOf (k + J + 1)⟩) := by
  refine DrainWalk.step1Acc_of_interp (Cfg.placed_infix hp hJ) hz ?_
  simp only [Directive.interp]
  split <;> first | rfl | (split <;> rfl)

/-- **`Classified.ev` at the alignment padding at a phase** (`nops`), where the layout gives it bytes, on
`x64ClsB`: the state and its place's facts as they were, at the next directive. -/
theorem ev_nop (hp : Placed wCode k) {J : Nat} (hJ : J ∈ nops) (hz : 0 < Host.layout.size (k + J)) {P : Gen.Site}
    {tb : BitVec 64} {g g' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s) (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨hal, hF, hb, hb1, hJ1⟩ := nops_ok J hJ
  have hJl : J < wCode.length := by omega
  have hno := instrAt_align hal
  -- the step: the view, at the next directive, no entry
  have hst := stepS_of_step1Acc (align_step hp hal hz { s.data with dmem := m })
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ := by simp [view, hpc]
  have h1 : stepS Host.exe (view s m) fun st _ ws ↦ st = ⟨{ s.data with dmem := m }, Host.addrOf (k + J + 1)⟩ ∧
      ∀ sp ∈ ws, ∀ a ∈ addrs sp, False := by
    rw [hv]; exact stepS.mono (fun _ _ ws h ↦ ⟨h.1, fun sp hsp a ha ↦ h.2 sp hsp a (mem_addrs ha).1
      (mem_addrs ha).2⟩) hst
  have hl : l = ⟨{ s.data with dmem := m }, Host.addrOf (k + J + 1)⟩ :=
    hmv.2 (fun _ y ↦ y.1 = ⟨{ s.data with dmem := m }, Host.addrOf (k + J + 1)⟩) (.inr ⟨hnl, by
      change stepS Host.exe (view s m) _
      exact stepS.mono (fun st _ _ h _ _ ↦ h.1) h1⟩)
  have hes : ∀ e ∈ es, ∀ y ∈ e.bytes, ¬ True := quiet_moves (Trk := fun _ ↦ True) hnl (stepS.mono (fun st _ ws h ↦
    ⟨fun sp hsp a ha _ ↦ h.2 sp hsp a ha, fun a _ ↦ by rw [h.1]⟩) h1) hmv
  subst hl
  -- the facts at the padding carry over
  obtain ⟨hphs, hrems, hwks, hths⟩ := ph_atB (m0 := m0) (Rx := Rx) (O := O) hp hJl hpc
  simp only [hb] at hphs
  rw [hphs] at hph
  obtain ⟨hux, hlo, hc, hpf, hpo⟩ := facts_of hF hph
  have hth : LoopTh L tb s := hths tb (hsm.1 (by rw [(ph_atB hp hJl hpc).1, hb, hph]; simp))
    (fun h ↦ by rw [h] at hF; cases hF) (fun h ↦ by rw [h] at hF; cases hF)
  have hag : ∀ q, x64Pv L tb q → m.get? q = s.data.dmem.get? q := hsm.2
  obtain ⟨k1, k2, k3, k4, k5⟩ := facts_keep (l := ⟨{ s.data with dmem := m }, Host.addrOf (k + J + 1)⟩) (K := lk J)
    hth (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hag hlo hc hpf
  have hux' := ux_keep (as := ux J) (l := ⟨{ s.data with dmem := m }, Host.addrOf (k + J + 1)⟩) hth
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hag hux
  -- the next directive reads the state as the padding does
  obtain ⟨hph2, hrem2, hwk2, -⟩ := ph_atB (L := L) (m0 := m0) (Rx := Rx) (O := O)
    (l := ⟨{ s.data with dmem := m }, Host.addrOf (k + J + 1)⟩) hp hJ1 rfl
  simp only [hb1] at hph2
  have hlk : lk (J + 1) = lk J := (lk_steady J hJl hno).symm
  have hux1 : ux (J + 1) = ux J := (ux_steady J hJl hno).symm
  refine ev_stay (phOf_cases hpo) ?_ ?_ (by rw [hwk2, hwks]) fun e he x hx ↦ ?_
  · rw [hph2, loopPhT_congr hux1 hlk]
    unfold loopPhT
    simp only [show UX L m0 J _ from hux', ↓reduceIte]
    rw [loopPh_of (LK.factual_of hF) ⟨k1, k2, k3⟩, k4, hpo]
  · rw [hrem2, hrems, hlk, k5]
  · obtain ⟨y, hy, -⟩ := hx
    exact (hes e he y hy trivial).elim

end

end ProverAsm.Threads.Inv
