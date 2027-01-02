import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WTab
import ProverX64V3Clmul.Runtime.Threads.Inv.ClassifyLoop

/-!
# `Classified.ev` at the loop's register-only directives, from the tables (`Inv/Table/WTab.lean`)

- `x64ClsT`: `x64Cls` whose loop places also ask the table's atoms (`ux`, `Atom.holds`): U4's facts and the flags
  the branches' picks read. At merge it is `x64Cls`.
- `opStep`: **the shape lemma of every instruction the symbolic executor steps**: from a state that a symbolic
  state describes, the instruction is one machine step to a state that the executor's result describes, at the
  exit's place (`PcOk`). `reg_moves`: on `X64.arch` from `init []` (no memory): the move's end as the executor says,
  memory as it was, no entry.
- `facts_keep`, `facts_weak`: a place's facts, phase and remembered generation carry over a step that keeps their
  footprint (`LK.regs`, `LK.fls`, `Atom.regs`, `Atom.fls`, the thread's private bytes), and from a place to a
  weaker one (`LK.weak`).
- `facts_weakZ`: a branch on ZF lands at the kind it picks (`LK.weakZ`), ZF read by `zfEq` or the join's ZF.
- `known_sound`, `evalB_sound`: the flags a place's facts fix are the state's, so a branch ruled out by them is not
  taken.
- **`ev_keep`**: `Classified.ev` at every directive `keepOk` accepts (43 of the loop's), one theorem.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

/-- The address of the array's length in the pool's block. -/
def lenAt (L : PoolLayout) : BitVec 64 := L.p + BitVec.ofNat 64 poolWorkers + 8#64

/-- **What an atom says of a state of the loop**, the pool at `L`, the memory at `S0` being `m0`. -/
def Atom.holds (L : PoolLayout) (m0 : DataMem) : Atom → MachineState → Prop
  | .zfEq, l => l.data.status.zf = decide (reg l.data .r12 = reg l.data .r13)
  | .rsiLen, l => WordAt m0 (lenAt L) 8 (reg l.data .rsi).toNat
  | .cf, l => l.data.status.cf = true
  | .raxWp, l => reg l.data .rax = L.wp
  | .rcxWp, l => reg l.data .rcx = L.wp
  | .rdxF56, l => WordAt l.data.dmem (rspOf l.data + 56#64) 8 (reg l.data .rdx).toNat
  | .rsiF56, l => WordAt l.data.dmem (rspOf l.data + 56#64) 8 (reg l.data .rsi).toNat
  | .raxF16, l => WordAt l.data.dmem (rspOf l.data + 16#64) 8 (reg l.data .rax).toNat
  | .above, l => l.data.status.cf = false ∧ l.data.status.zf = false

/-- The atoms of directive `j` hold. -/
def UX (L : PoolLayout) (m0 : DataMem) (j : Nat) (l : MachineState) : Prop := ∀ a ∈ ux j, a.holds L m0 l

open Classical in
/-- The phase at directive `j` of the loop: `loopPh` when the table's atoms hold, else none. -/
noncomputable def loopPhT [Host] (L : PoolLayout) (m0 : DataMem) (j : Nat) (l : MachineState) : Option Ph :=
  if UX L m0 j l then loopPh L m0 (lk j) l else none

/-- **`x64Cls` with the table's atoms** at the loop's places. -/
noncomputable def x64ClsT [Host] (L : PoolLayout) (k : Nat) (m0 : DataMem) (Rx : BitVec 64 → Prop)
    (O : Gen.Cls MachineState) : Gen.Cls MachineState :=
  { x64Cls L k m0 Rx O with
    ph := fun l ↦ match loopIdx k l.pc with
      | some j => loopPhT L m0 j l
      | none => O.ph l }

/-- A flag of a state. -/
def Fl.get (l : MachineState) : Fl → Bool
  | .cf => l.data.status.cf | .zf => l.data.status.zf | .sf => l.data.status.sf

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}

/-- At a place of the loop a table steady over the directives of no step reads as at the instruction there. -/
theorem tab_first {α : Type} {f : Nat → α} (hf : ∀ j < wCode.length, instrAt wCode j = false → f j = f (j + 1))
    (hp : Placed wCode k) {J : Nat} (hJ : J < wCode.length) {j0 : Nat}
    (hj : loopIdx k (Host.addrOf (k + J)) = some j0) : f j0 = f J := by
  obtain ⟨j1, hf1, hle, hno⟩ := loopIdx_at hp hJ
  rw [hj] at hf1; cases hf1
  suffices ∀ d, j0 + d ≤ J → f j0 = f (j0 + d) by simpa [Nat.add_sub_cancel' hle] using this (J - j0) (by omega)
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [ih (by omega), hf (j0 + d) (by omega) (hno _ (by omega) (by omega))]
    rfl

/-- Two directives with the same tables read a state alike. -/
theorem loopPhT_congr {j j' : Nat} (h1 : ux j = ux j') (h2 : lk j = lk j') (l : MachineState) :
    loopPhT L m0 j l = loopPhT L m0 j' l := by
  have e : UX L m0 j l ↔ UX L m0 j' l := by simp only [UX, h1]
  unfold loopPhT
  rw [h2]
  by_cases h : UX L m0 j l
  · simp only [h, e.1 h, ↓reduceIte]
  · simp only [h, mt e.2 h, ↓reduceIte]

/-- **At an instruction of the loop `x64ClsT` reads the tables there**, and a state at a phase there is its thread's
(`LoopTh`). -/
theorem ph_atT (hp : Placed wCode k) {J : Nat} (hJ : J < wCode.length) {l : MachineState}
    (hpc : l.pc = Host.addrOf (k + J)) :
    (x64ClsT L k m0 Rx O).ph l = loopPhT L m0 J l ∧ (x64ClsT L k m0 Rx O).rem l = loopRem (lk J) l ∧
      (x64ClsT L k m0 Rx O).wk l = true ∧
      ∀ tb, (x64ClsT L k m0 Rx O).th tb l → lk J ≠ .start → lk J ≠ .none → LoopTh L tb l := by
  obtain ⟨j0, hf, -, -⟩ := loopIdx_at hp hJ
  have hlk : lk j0 = lk J := tab_first lk_steady hp hJ hf
  have hux : ux j0 = ux J := tab_first ux_steady hp hJ hf
  refine ⟨?_, ?_, ?_, fun tb hth h1 h2 ↦ hth.1 j0 (by rw [hpc]; exact hf) (hlk ▸ h1) (hlk ▸ h2)⟩
  · simp only [x64ClsT, hpc, hf]; exact loopPhT_congr hux hlk l
  · simp only [x64ClsT, x64Cls, hpc, hf, hlk]
  · simp only [x64ClsT, x64Cls, hpc, hf]

omit [Host] in
theorem LK.factual_of {k : LK} (h : k.isF = true) : k.factual := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; cases h)

/-- **A place read through its facts at a phase has them**, the table's atoms among them. -/
theorem facts_of {J : Nat} (hF : (lk J).isF = true) {l : MachineState} {p : Ph}
    (h : loopPhT L m0 J l = some p) :
    UX L m0 J l ∧ LoopOk L m0 l ∧ CntFact L (lk J) l ∧ PlaceFact L (lk J) l ∧ phOf (lk J) l = some p := by
  unfold loopPhT at h
  split at h
  · next hu =>
    obtain ⟨h1, h2, h3⟩ := facts_of_loopPh (LK.factual_of hF) h
    exact ⟨hu, h1, h2, h3, (loopPh_of (LK.factual_of hF) ⟨h1, h2, h3⟩).symm.trans h⟩
  · cases h

omit [Host] in
/-- The phase of a place read through its facts is one of the loop's. -/
theorem phOf_cases {k : LK} {l : MachineState} {p : Ph} (h : phOf k l = some p) :
    p = .idle ∨ p = .gated ∨ p = .take ∨ p = .exit := by
  cases k <;> simp only [phOf] at h <;> (try split at h) <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp

/-! ## Facts across a step -/

/-- **A place's facts, phase and remembered generation carry over** to a state with the same registers and flags
of their footprint whose memory agrees on the thread's private bytes. -/
theorem facts_keep {K : LK} {tb : BitVec 64} {s l : MachineState} (hth : LoopTh L tb s)
    (hr : ∀ r ∈ K.regs, reg l.data r = reg s.data r) (hf : ∀ f ∈ K.fls, f.get l = f.get s)
    (hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q)
    (hok : LoopOk L m0 s) (hc : CntFact L K s) (hpf : PlaceFact L K s) :
    LoopOk L m0 l ∧ CntFact L K l ∧ PlaceFact L K l ∧ phOf K l = phOf K s ∧ loopRem K l = loopRem K s := by
  have h12 := hr .r12 (by simp [LK.regs])
  have h13 := hr .r13 (by simp [LK.regs])
  have hsp : rspOf l.data = rspOf s.data := hr .rsp (by simp [LK.regs])
  have hfr := frame_agree hth hag
  have hrec := recOf_of hth hsp hag
  have hrem : frRem l = frRem s := by
    unfold frRem; rw [hsp]; exact wordOf_congr fun j hj ↦ hfr 64 (by omega) j hj
  refine ⟨loopOk_of hok hth (hr _ (by simp [LK.regs])) (hr _ (by simp [LK.regs])) (hr _ (by simp [LK.regs]))
    (hr _ (by simp [LK.regs])) hsp hag, ?_, ?_, ?_, ?_⟩
  · unfold CntFact at hc ⊢
    split <;> (rename_i h; simp only [h] at hc; exact cntIn_of hc hth hsp hag)
  · have hfrR : FrR s → FrR l := fun h ↦ frR_of h hth h13 hsp hag
    cases K with
    | idleR => exact hfrR hpf
    | idleGR => exact fun h ↦ hfrR (hpf (by rw [← h12, ← h13]; exact h))
    | idleC => exact ⟨hfrR hpf.1, by rw [h12, hrec]; exact hpf.2⟩
    | idleC2 => exact ⟨hfrR hpf.1, by rw [h12, hrec]; exact hpf.2⟩
    | idleH => exact ⟨hfrR hpf.1, by rw [h12, hrec]; exact hpf.2⟩
    | park n =>
      have hx : ∀ r, r = .r8 ∨ r = .rdi ∨ r = .rsi ∨ r = .rdx → reg l.data r = reg s.data r := fun r h ↦
        hr r (by rcases h with rfl | rfl | rfl | rfl <;> simp [LK.regs])
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hpf
      refine ⟨by rw [h12, hrec]; exact p1, fun h ↦ by rw [h13, hrec]; exact p2 h, fun h ↦ ?_, fun h ↦ ?_,
        fun h ↦ by rw [hx .r8 (by simp)]; exact p5 h, fun h j hj ↦ ?_, fun h ↦ by rw [hx .rdi (by simp)]; exact p7 h,
        fun h ↦ by rw [hx .rsi (by simp), h13]; exact p8 h, fun h ↦ by rw [hx .rdx (by simp)]; exact p9 h⟩
      · rw [hsp]; exact wordAt_of_agree (fun j hj ↦ hfr 24 (by omega) j hj) (p3 h)
      · have := hf .zf (by simp [LK.fls, h]); simp only [Fl.get] at this
        rw [this]; exact p4 h
      · have e := hfr 0 (by omega) j (by omega)
        simp only [BitVec.add_zero] at e
        rw [hsp, e]; exact p6 h j hj
    | idleZ =>
      have := hf .zf (by simp [LK.fls]); simp only [Fl.get] at this
      exact this.trans hpf
    | idleRZ =>
      have := hf .zf (by simp [LK.fls]); simp only [Fl.get] at this
      exact ⟨hfrR hpf.1, this.trans hpf.2⟩
    | gatedS =>
      have := hf .sf (by simp [LK.fls]); simp only [Fl.get] at this
      show _ = _; rw [this, hr .rax (by simp [LK.regs])]; exact hpf
    | gatedA => show _ < _; rw [hr .rax (by simp [LK.regs])]; exact hpf
    | gatedJ => exact ⟨by rw [hr .rax (by simp [LK.regs])]; exact hpf.1,
        by rw [hr .rax (by simp [LK.regs]), hr .rcx (by simp [LK.regs])]; exact hpf.2⟩
    | _ => trivial
  · cases K <;> simp only [phOf, h12, h13]
    have := hf .zf (by simp [LK.fls]); simp only [Fl.get] at this
    rw [this]
  · cases K <;> simp only [loopRem, h12, h13, hrem]

omit [Host] in
/-- **The atoms carry over** likewise. -/
theorem ux_keep {as : List Atom} {tb : BitVec 64} {s l : MachineState} (hth : LoopTh L tb s)
    (hr : ∀ r ∈ as.flatMap Atom.regs, reg l.data r = reg s.data r)
    (hf : ∀ f ∈ as.flatMap Atom.fls, f.get l = f.get s)
    (hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q)
    (h : ∀ a ∈ as, a.holds L m0 s) : ∀ a ∈ as, a.holds L m0 l := by
  intro a ha
  have hr' : ∀ r ∈ a.regs, reg l.data r = reg s.data r := fun r hr' ↦ hr r (List.mem_flatMap.2 ⟨a, ha, hr'⟩)
  have hf' : ∀ f ∈ a.fls, f.get l = f.get s := fun f hf' ↦ hf f (List.mem_flatMap.2 ⟨a, ha, hf'⟩)
  have hfr := frame_agree hth hag
  have hs := h a ha
  have hsp : .rsp ∈ a.regs → rspOf l.data = rspOf s.data := hr' .rsp
  cases a with
  | zfEq =>
    have := hf' .zf (by simp [Atom.fls]); simp only [Fl.get] at this
    show _ = _; rw [this, hr' .r12 (by simp [Atom.regs]), hr' .r13 (by simp [Atom.regs])]; exact hs
  | rsiLen => show WordAt _ _ _ _; rw [hr' .rsi (by simp [Atom.regs])]; exact hs
  | cf =>
    have := hf' .cf (by simp [Atom.fls]); simp only [Fl.get] at this
    exact this.trans hs
  | raxWp => exact (hr' .rax (by simp [Atom.regs])).trans hs
  | rcxWp => exact (hr' .rcx (by simp [Atom.regs])).trans hs
  | rdxF56 =>
    show WordAt _ _ _ _
    rw [hsp (by simp [Atom.regs]), hr' .rdx (by simp [Atom.regs])]
    exact wordAt_of_agree (fun j hj ↦ hfr 56 (by omega) j hj) hs
  | rsiF56 =>
    show WordAt _ _ _ _
    rw [hsp (by simp [Atom.regs]), hr' .rsi (by simp [Atom.regs])]
    exact wordAt_of_agree (fun j hj ↦ hfr 56 (by omega) j hj) hs
  | raxF16 =>
    show WordAt _ _ _ _
    rw [hsp (by simp [Atom.regs]), hr' .rax (by simp [Atom.regs])]
    exact wordAt_of_agree (fun j hj ↦ hfr 16 (by omega) j hj) hs
  | above =>
    have h1 := hf' .cf (by simp [Atom.fls]); have h2 := hf' .zf (by simp [Atom.fls])
    simp only [Fl.get] at h1 h2
    exact ⟨h1.trans hs.1, h2.trans hs.2⟩

omit [Host] in
theorem LK.weak_iff {K K' : LK} (h : LK.weak K K' = true) :
    (K = .idleRZ ∧ K' = .idleR) ∨ (K = .idleH ∧ K' = .park 0) ∨ ∃ a b, K = .park a ∧ K' = .park b ∧ b ≤ a ∧ b ≤ 2 := by
  cases K <;> cases K' <;> simp_all [LK.weak]

omit [Host] in
/-- **The facts of a place give those of a weaker one**, the same phase and remembered generation. -/
theorem facts_weak {K K' : LK} (hw : LK.weak K K' = true) {s : MachineState} (hc : CntFact L K s)
    (hpf : PlaceFact L K s) :
    CntFact L K' s ∧ PlaceFact L K' s ∧ phOf K' s = phOf K s ∧ loopRem K' s = loopRem K s := by
  rcases LK.weak_iff hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab, hb⟩
  · exact ⟨hc, hpf.1, rfl, rfl⟩
  · refine ⟨hc, ⟨hpf.2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, rfl, ?_⟩
    simp only [loopRem, frRem]; exact hpf.1.2
  · obtain ⟨p1, p2, p3, -, -, -, -, -, -⟩ := hpf
    exact ⟨hc, ⟨p1, fun h ↦ p2 (by omega), fun h ↦ p3 (by omega), by omega, by omega, by omega, by omega,
      by omega, by omega⟩, rfl, rfl⟩

omit [Host] in
/-- **A branch on ZF picks the phase**: with ZF `z` read by the facts (`zfEq`, or the join's ZF), the facts of the
kind it picks, the same phase and remembered generation. -/
theorem facts_weakZ {K K' : LK} {z : Bool} (hw : LK.weakZ K K' z = true) {s : MachineState}
    (hzf : s.data.status.zf = z) (hq : K = .gatedT ∨ Atom.zfEq.holds L m0 s) (hc : CntFact L K s)
    (hpf : PlaceFact L K s) :
    CntFact L K' s ∧ PlaceFact L K' s ∧ phOf K' s = phOf K s ∧ loopRem K' s = loopRem K s := by
  have heq : K ≠ .gatedT → (reg s.data .r12 = reg s.data .r13 ↔ z = true) := fun hK ↦ by
    have h := hq.resolve_left hK
    simp only [Atom.holds] at h
    rw [← hzf, h, decide_eq_true_iff]
  cases K <;> cases K' <;> cases z <;> simp only [LK.weakZ, reduceCtorEq] at hw <;>
    first
    | exact ⟨hc, trivial, by simp [phOf, hzf], rfl⟩
    | (have h := heq (by decide)
       simp only [Bool.false_eq_true, iff_false, iff_true] at h
       exact ⟨hc, by first | trivial | exact hpf h, by simp [phOf, h], by simp [loopRem, h]⟩)

omit [Host] in
theorem LK.weakZ_isF {K K' : LK} {v : Bool} (h : LK.weakZ K K' v = true) : K'.isF = true := by
  cases K' <;> first | rfl | (cases K <;> cases v <;> simp [LK.weakZ] at h)

omit [Host] in
/-- **The flags a place's facts fix are the state's.** -/
theorem known_sound {J : Nat} {s : MachineState} (hu : UX L m0 J s) (hpf : PlaceFact L (lk J) s) :
    ∀ f b, known (lk J) (ux J) f = some b → f.get s = b := by
  intro f b h
  cases f with
  | cf =>
    simp only [known] at h
    split at h
    · next hm => cases h; exact hu _ hm
    · split at h
      · next hm => cases h; exact (hu _ hm).1
      · cases h
  | zf =>
    simp only [known] at h
    split at h
    · next hm => cases h; exact (hu _ hm).2
    · split at h
      · next he => cases h; rw [he] at hpf; exact hpf
      · next he => cases h; rw [he] at hpf; exact hpf.2
      · next he => cases h; rw [he] at hpf; exact hpf.2.2.2.1 (.inl rfl)
      · next he => cases h; rw [he] at hpf; exact hpf.2.2.2.1 (.inr rfl)
      · cases h
  | sf => cases h

/-- **A branch's condition under the known flags** is its value in an environment with the state's flags. -/
theorem evalB_sound {kn : Fl → Option Bool} {env : Env} (hkn : ∀ f b, kn f = some b → (f.sym.eval env) = b) :
    ∀ n c b, evalB kn n c = some b → c.eval env = b
  | 0, _, _, h => by cases h
  | n + 1, c, b, h => by
    cases c with
    | lit b' => simp only [evalB, Option.some.injEq] at h; exact h
    | not c => simp only [evalB, Option.map_eq_some_iff] at h
               obtain ⟨b', h1, rfl⟩ := h; simp [SBool.eval, evalB_sound hkn n c b' h1]
    | or a c =>
      simp only [evalB] at h
      have ha := evalB_sound hkn n a; have hc := evalB_sound hkn n c
      split at h <;> cases h <;> simp_all [SBool.eval]
    | and a c =>
      simp only [evalB] at h
      have ha := evalB_sound hkn n a; have hc := evalB_sound hkn n c
      split at h <;> cases h <;> simp_all [SBool.eval]
    | flagCF => exact hkn .cf b h
    | flagZF => exact hkn .zf b h
    | flagSF => exact hkn .sf b h
    | _ => cases h

/-! ## The step -/

/-- **One instruction the symbolic executor steps is one machine step** to a state its result describes, at the
exit's place. -/
theorem opStep (hp : Placed wCode k) {J : Nat} {S S' : SState} {x : Exit} (h : opAt wCode J S = some (S', x))
    {env : Env} (hwf : env.WFRo) {m : MachineData} (hm : Match env S m)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + J + 1)).toBitVec) :
    step1Acc env.Rd env.Wr Host.exe ⟨m, Host.addrOf (k + J)⟩
      (fun st ↦ Match env S' st.data ∧ PcOk env x (Host.addrOf (k + J + 1)) st) := by
  unfold opAt at h
  split at h
  · rename_i w op hj
    have hk := Cfg.placed_infix hp hj
    have hz : 0 < Host.layout.size (k + J) := by
      unfold Kraken.Layout.size
      rw [hk.cons.1]
      exact Host.layout.instrSize_pos _
    exact DrainWalk.step1Acc_of_interp hk hz
      (stepOp_ok op S S' x m ⟨Host.addrOf (k + J), Host.addrOf (k + J + 1)⟩ hwf hm h hret)
  · cases h

variable {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A register-only move on `X64.arch`** (the executor steps it from `init []`): its end is as the executor says,
in the environment of the state with the view's memory, memory as it was, and no entry names a byte. -/
theorem reg_moves (hp : Placed wCode k) {J : Nat} {S' : SState} {x : Exit}
    (hq : opAt wCode J (init []) = some (S', x)) (hx : ∀ l, x ≠ .call l)
    {s : MachineState} {m : DataMem} (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc)
    {tb : BitVec 64} {g g' : G} {l : MachineState} {es : List Ent}
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Match (Env.ofMachine { s.data with dmem := m } []) S' l.data ∧
      PcOk (Env.ofMachine { s.data with dmem := m } []) x (Host.addrOf (k + J + 1)) l ∧
      (∀ q, l.data.dmem.get? q = m.get? q) ∧ ∀ e ∈ es, ∀ y ∈ e.bytes, False := by
  have hst := stepS_of_step1Acc (opStep hp hq (Env.wf_nil _).toWFRo (match_nil { s.data with dmem := m })
    fun l h ↦ absurd h (hx l))
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ := by simp [view, hpc]
  have hnw : ∀ ws : List (Std.Rco Kraken.AddressBound),
      (∀ sp ∈ ws, SpanOk (Env.ofMachine { s.data with dmem := m } []).Wr sp) →
      ∀ sp ∈ ws, ∀ a ∈ addrs sp, False := fun ws h sp hsp a ha ↦ by
    obtain ⟨r, b, n, hr, -⟩ := h sp hsp a (mem_addrs ha).1 (mem_addrs ha).2
    simp [Env.ofMachine] at hr
  have hmem : ∀ st : MachineState, Match (Env.ofMachine { s.data with dmem := m } []) S' st.data →
      ∀ q, st.data.dmem.get? q = m.get? q := fun st hm q ↦
    hm.outside q fun r b n h ↦ by simp [Env.ofMachine] at h
  have h1 : stepS Host.exe (view s m) fun st _ ws ↦ (Match (Env.ofMachine { s.data with dmem := m } []) S' st.data ∧
      PcOk (Env.ofMachine { s.data with dmem := m } []) x (Host.addrOf (k + J + 1)) st) ∧
      ∀ sp ∈ ws, ∀ a ∈ addrs sp, False := by
    rw [hv]; exact stepS.mono (fun _ _ ws h ↦ ⟨h.1, hnw ws h.2⟩) hst
  obtain ⟨hm, hpc'⟩ := hmv.2 (fun _ y ↦ Match (Env.ofMachine { s.data with dmem := m } []) S' y.1.data ∧
      PcOk (Env.ofMachine { s.data with dmem := m } []) x (Host.addrOf (k + J + 1)) y.1) (.inr ⟨hnl, by
    change stepS Host.exe (view s m) _
    exact stepS.mono (fun st _ _ h _ _ ↦ h.1) h1⟩)
  have hq := quiet_moves (Trk := fun _ ↦ True) hnl (stepS.mono (fun st _ ws h ↦
    ⟨fun sp hsp a ha _ ↦ h.2 sp hsp a ha, fun a _ ↦ hmem st h.1.1 a⟩) h1) hmv
  exact ⟨hm, hpc', hmem l hm, fun e he y hy ↦ hq e he y hy trivial⟩

/-- **The symbolic state after an exit that keeps (`exitOk`) lands at a place of the loop with the phase and the
remembered generation of the start**, the start's facts carried by `facts_weak` and `facts_keep`. -/
theorem land {J J' : Nat} {S' : SState} {z : Option Bool} (hF : (lk J).isF = true) (hok : exitOk J S' J' z = true)
    {tb : BitVec 64} {s l : MachineState} (hz : ∀ v, z = some v → s.data.status.zf = v)
    (hth : LoopTh L tb s) (hux : UX L m0 J s) (hlo : LoopOk L m0 s) (hc : CntFact L (lk J) s)
    (hpf : PlaceFact L (lk J) s) {env : Env} (henv : ∀ r, env.regs r = reg s.data r)
    (hfl : env.flags = s.data.status) (hm : Match env S' l.data)
    (hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q) :
    J' < wCode.length ∧ loopPhT L m0 J' l = phOf (lk J) s ∧ loopRem (lk J') l = loopRem (lk J) s := by
  simp only [exitOk, edgeOk, keepS, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨hlt, hkk⟩, ⟨⟨-, hregs⟩, hfls⟩, hsub⟩ := hok
  -- the facts of `J'` at the start
  obtain ⟨hc', hpf', hpo', hrm'⟩ : CntFact L (lk J') s ∧ PlaceFact L (lk J') s ∧ phOf (lk J') s = phOf (lk J) s ∧
      loopRem (lk J') s = loopRem (lk J) s := by
    rcases hkk with (h | h) | h
    · rw [h]; exact ⟨hc, hpf, rfl, rfl⟩
    · exact facts_weak h hc hpf
    · cases z with
      | none => cases h
      | some v =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        exact facts_weakZ h.1 (hz v rfl) (h.2.imp id fun h ↦ hux _ h) hc hpf
  -- the footprint as it was
  have hr : ∀ r, S'.reg r = some (.reg r) → reg l.data r = reg s.data r := fun r h ↦
    (hm.regs r _ h).trans (henv r)
  have hf : ∀ f : Fl, f.of S' = some f.sym → f.get l = f.get s := fun f h ↦ by
    obtain ⟨h1, h2, h3, -⟩ := hm.flags
    cases f
    · exact (h1 _ h).trans (by simp [Fl.sym, SBool.eval, hfl, Fl.get])
    · exact (h2 _ h).trans (by simp [Fl.sym, SBool.eval, hfl, Fl.get])
    · exact (h3 _ h).trans (by simp [Fl.sym, SBool.eval, hfl, Fl.get])
  obtain ⟨hlo', hc'', hpf'', hpo'', hrm''⟩ := facts_keep hth (fun r h ↦ hr r (hregs r h))
    (fun f h ↦ hf f (hfls f h)) hag hlo hc' hpf'
  have hux'' : ∀ a ∈ ux J', a.holds L m0 l := fun a ha ↦ by
    rcases hsub a ha with ⟨⟨ha', har⟩, haf⟩ | he
    · exact ux_keep (as := [a]) hth (fun r h ↦ hr r (har r (by simpa using h)))
        (fun f h ↦ hf f (haf f (by simpa using h))) hag (fun b hb ↦ by
          rw [List.mem_singleton.1 hb]; exact hux a ha') a (List.mem_singleton_self a)
    · cases a <;> simp only [estab, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at he
      obtain ⟨⟨hz', h12⟩, h13⟩ := he
      show l.data.status.zf = _
      rw [hm.flags.2.1 _ hz', hr _ h12, hr _ h13]
      simp [SBool.eval, Sym.eval, CmpOp.apply, low, henv]
      rw [Bool.eq_iff_iff]
      simp
  have hF' : (lk J').isF = true := by
    rcases hkk with (h | h) | h
    · rw [h]; exact hF
    · rcases LK.weak_iff h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨a, b, -, h, -⟩ <;> rw [h] <;> rfl
    · cases z with
      | none => cases h
      | some v => simp only [Bool.and_eq_true] at h; exact LK.weakZ_isF h.1
  refine ⟨hlt, ?_, by rw [hrm'', hrm']⟩
  have hu : UX L m0 J' l := hux''
  unfold loopPhT
  simp only [hu, ↓reduceIte]
  rw [loopPh_of (LK.factual_of hF') ⟨hlo', hc'', hpf''⟩, hpo'', hpo']

/-- **A move from a loop phase to the same phase, the remembered generation and kind kept, its entries off the
tracked bytes, is that phase's `Ev`.** -/
theorem ev_stay {C : Gen.Cls MachineState} {P : Gen.Site} {p : Ph}
    (hp4 : p = .idle ∨ p = .gated ∨ p = .take ∨ p = .exit) {s l : MachineState} {m : DataMem} {es : List Ent}
    (hph : C.ph l = some p) (hrem : C.rem l = C.rem s) (hwk : C.wk l = C.wk s) (hoff : Gen.Off x64Rd P.Trk es) :
    Gen.Ev (arch lib Call Spawn) x64Rd C P p s m l es := by
  rcases hp4 with rfl | rfl | rfl | rfl
  · exact ⟨hwk, hoff, .inl ⟨hph, hrem⟩⟩
  · exact ⟨⟨hrem, hwk⟩, .inl ⟨.inl hph, .inl hoff⟩⟩
  · exact ⟨⟨hrem, hwk⟩, .inl ⟨hph, .inl hoff⟩⟩
  · exact ⟨⟨hrem, hwk⟩, .inl ⟨hph, .inl hoff⟩⟩

omit [Host] in
/-- The loop's label `l` is at its directive. -/
theorem labelIdx_spec {l : Label} {J' : Nat} (h : labelIdx l = some J') : wCode[J']? = some (.label l) := by
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  rw [List.getElem?_eq_getElem hlt]
  split at hp
  · next l' he => rw [he, beq_iff_eq.1 hp]
  · cases hp

/-- **`Classified.ev` at every register-only directive of the loop that keeps its place's facts** (`keepOk`: 52, 53,
56, 58, 61, 62, 64, 65, 67, 68, 71, 73, 77, 78, 82, 87, 91, 97, 99, 100, 104-106, 149, 152, 153, 155, 161, 162,
170-172, 174, 175, 178, 179, 192, 193, 202, 203, 208-210: 43 directives), on `x64ClsT`. The branches on ZF that
pick the phase (53, 65, 105, 193, 209 by `zfEq`, which 52, 64, 104, 192, 208 set; 202 by the join's ZF) land at the
kind they pick (`LK.weakZ`). Named premise as `ev_load63`'s: the directive is not the library's (`hnl`). -/
theorem ev_keep (hp : Placed wCode k) {J : Nat} (hJ : keepOk J = true) {P : Gen.Site} {tb : BitVec 64} {g g' : G}
    {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph} (hpc : s.pc = Host.addrOf (k + J))
    (hnl : ¬ lib s.pc) (hph : (x64ClsT L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsT L k m0 Rx O) tb m s) (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsT L k m0 Rx O) P p s m l es := by
  unfold keepOk at hJ
  rw [Bool.and_eq_true] at hJ
  obtain ⟨hF, hJ⟩ := hJ
  have hJl : J < wCode.length := by
    by_contra h
    have e : opAt wCode J (init []) = none := by simp [opAt, List.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp [e] at hJ
  obtain ⟨hphs, hrems, hwks, hths⟩ := ph_atT (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJl hpc
  rw [hphs] at hph
  obtain ⟨hux, hlo, hc, hpf, hpo⟩ := facts_of hF hph
  have hth : LoopTh L tb s := hths tb (hsm.1 (by rw [hphs, hph]; simp))
    (fun h ↦ by rw [h] at hF; cases hF) (fun h ↦ by rw [h] at hF; cases hF)
  -- landing at `J'` with the step's result is a stay
  have hgo : ∀ {S' : SState} {J' : Nat} {z : Option Bool}, exitOk J S' J' z = true →
      (∀ v, z = some v → s.data.status.zf = v) →
      Match (Env.ofMachine { s.data with dmem := m } []) S' l.data → (∀ q, l.data.dmem.get? q = m.get? q) →
      (∀ e ∈ es, ∀ y ∈ e.bytes, False) → l.pc = Host.addrOf (k + J') →
      Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsT L k m0 Rx O) P p s m l es := fun hok hz hm hmem hes hpcl ↦ by
    obtain ⟨hJ'l, hph', hrem'⟩ := land hF hok hz hth hux hlo hc hpf (fun _ ↦ rfl) rfl hm fun q hq ↦
      (hmem q).trans (hsm.2 q hq)
    obtain ⟨hph2, hrem2, hwk2, -⟩ := ph_atT (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJ'l hpcl
    refine ev_stay (P := P) (phOf_cases hpo) (by rw [hph2, hph', hpo]) (by rw [hrem2, hrems, hrem'])
      (by rw [hwk2, hwks]) fun e he x hx ↦ ?_
    obtain ⟨y, hy, -⟩ := hx
    exact (hes e he y hy).elim
  -- the conditions the facts fix
  have hcond : ∀ c b, condAt J c = some b → c.eval (Env.ofMachine { s.data with dmem := m } []) = b :=
    fun c b h ↦ evalB_sound (fun f b hf ↦ by
      have := known_sound hux hpf f b hf
      cases f <;> exact this) 4 c b h
  -- ZF on an edge of a branch on it
  have hzf : ∀ c b, c.eval (Env.ofMachine { s.data with dmem := m } []) = b →
      ∀ v, zfOn c b = some v → s.data.status.zf = v := fun c b hc v hv ↦ by
    unfold zfOn at hv
    split at hv
    · cases hv; exact hc
    · cases hv; simp only [SBool.eval] at hc; rw [← hc]; simp [Env.ofMachine]
    · cases hv
  split at hJ
  · rename_i S' hq
    obtain ⟨hm, hpcl, hmem, hes⟩ := reg_moves hp hq (fun _ h ↦ by cases h) hpc hnl hmv
    exact hgo hJ (fun _ h ↦ by cases h) hm hmem hes hpcl
  · rename_i S' l0 hq
    split at hJ
    · rename_i J' hl
      obtain ⟨hm, hpcl, hmem, hes⟩ := reg_moves hp hq (fun _ h ↦ by cases h) hpc hnl hmv
      exact hgo hJ (fun _ h ↦ by cases h) hm hmem hes (hpcl.trans (Placed.label hp (labelIdx_spec hl)))
    · cases hJ
  · rename_i S' c l0 hq
    split at hJ
    · rename_i J' hl
      obtain ⟨hm, hpcl, hmem, hes⟩ := reg_moves hp hq (fun _ h ↦ by cases h) hpc hnl hmv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hJ
      obtain ⟨h1, h2⟩ := hJ
      simp only [PcOk] at hpcl
      by_cases hc : c.eval (Env.ofMachine { s.data with dmem := m } []) = true
      · simp only [hc, ↓reduceIte] at hpcl
        refine hgo (h1.resolve_left fun h ↦ ?_) (hzf c true hc) hm hmem hes
          (hpcl.trans (Placed.label hp (labelIdx_spec hl)))
        rw [hcond c false h] at hc; cases hc
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpcl
        refine hgo (h2.resolve_left fun h ↦ hc (hcond c true h)) (hzf c false (by simpa using hc)) hm hmem hes
          hpcl
    · cases hJ
  · cases hJ

end

end ProverAsm.Threads.Inv
