import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WKinds2

/-!
# `Classified.ev` at W's locked steps on the count and on pool words, and the count's overflow branch

- **The count's `lock inc`/`lock dec`** (`ev_count`: 83 from `idleC`, one reference more; 89 from `park 0`, one
  less, ZF clear as the count stays positive): the `Thread`'s strong count, the thread's private word (its record's
  first 8 bytes, apart from its frame and thread-locals by `LayoutApart`): the place's other facts carry, the count's
  bounds move by one (`cntCap`).
- **The overflow branch** (`ev_ovf`: 84, `jle` to the `ud2` at 283 after the `lock inc`): register-only; the `ud2`'s
  place reads `idle` at `LoopOk` (`stopIS`), so both edges stay `idle`.

Named premises besides the kinds' before: the thread's private bytes are untracked (`hpt`, as `ev_blk`'s); the count
is mapped in the view and does not wrap (`hcm`).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

theorem count_ok :
    (84 < wCode.length ∧ blkAt 83 = none ∧ blkAt 84 = none ∧ lk 83 = .idleC ∧ lk 84 = .idleC2 ∧ ux 84 = [] ∧
      DrainWalk.oneStep wCode 83 (Pool.tAt .r12 8 (-16)) (aS 83 (Pool.tAt .r12 8 (-16))) = true ∧
      (aS 83 (Pool.tAt .r12 8 (-16))).mem = [⟨0, 0, 8, .bin .add .W64 (.load 0 0 8) (.lit 1)⟩] ∧
      keepAs (LK.regs .idleC) (aS 83 (Pool.tAt .r12 8 (-16))) (Pool.tAt .r12 8 (-16)) = true) ∧
    (90 < wCode.length ∧ blkAt 89 = none ∧ blkAt 90 = none ∧ lk 89 = .park 0 ∧ lk 90 = .idleZ ∧ ux 90 = [] ∧
      DrainWalk.oneStep wCode 89 (Pool.tAt .r12 8 0) (aS 89 (Pool.tAt .r12 8 0)) = true ∧
      (aS 89 (Pool.tAt .r12 8 0)).mem = [⟨0, 0, 8, .bin .sub .W64 (.load 0 0 8) (.lit 1)⟩] ∧
      (aS 89 (Pool.tAt .r12 8 0)).flags.zf =
        some (.cmp .eq .W64 (.bin .sub .W64 (.load 0 0 8) (.lit 1)) (.lit 0)) ∧
      keepAs (LK.regs .idleZ) (aS 89 (Pool.tAt .r12 8 0)) (Pool.tAt .r12 8 0) = true) := by decide +kernel

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

omit [Host] in
/-- **The count is the thread's private word, apart from its frame and the threads' thread-locals**
(`LayoutApart`, the record's region). -/
theorem cnt_apart (hlay : LayoutApart L) {tb : BitVec 64} {s : MachineState} (hth : LoopTh L tb s) {q : BitVec 64}
    (hq : InRange (recOf L s) 8 q) : x64Pv L tb q ∧ ¬ InRange (rspOf s.data) 72 q ∧
      ∀ i < L.T, L.tb i = tb → ¬ InRange (L.tls i).1 (L.tls i).2 q := by
  obtain ⟨i, h0, hi, htb, hst, -, h8, -⟩ := hth
  have hr : recOf L s = L.record i := by unfold recOf; rw [h8.2]
  rw [hr] at hq
  have hq' : InRange (L.record i) threadBytes q := by unfold InRange at hq ⊢; unfold threadBytes; omega
  refine ⟨⟨i, hi, htb, .inr (.inr (.inr ⟨h0, by unfold InRange at hq ⊢; omega⟩))⟩,
    fun hf ↦ hlay.2 i hi i hi 4 3 (by simp) _ _ rfl rfl q hq' (hst q hf),
    fun j hj _ ht ↦ hlay.2 i hi j hj 4 0 (by simp) _ _ rfl rfl q hq' ht⟩

/-- **`Classified.ev` at the count's `lock inc` and `lock dec`** (83, 89), on `x64ClsB`. Named premises: the
thread's private bytes are untracked (`hpt`); the count is mapped in the view and does not wrap (`hcm`). -/
theorem ev_count (hp : Placed wCode k) (hlay : LayoutApart L) {P : Gen.Site} {J : Nat} (hJ : J = 83 ∨ J = 89)
    {tb : BitVec 64} {gs gs' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpt : ∀ x, x64Pv L tb x → ¬ P.Trk x)
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hcm : Mapped m (recOf L s) 8 ∧ (recOf L s).toNat + 8 ≤ 2 ^ 64)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨⟨h84, hb83, hb84, hk83, hk84, hu84, hok83, hm83, hkp83⟩,
    ⟨h90, hb89, hb90, hk89, hk90, hu90, hok89, hm89, hz89, hkp89⟩⟩ := count_ok
  -- the common part: the step on the count alone, its word the entry's one moved by `d`
  have common : ∀ {J' : Nat} {o : Int} {v : Sym} {K : LK}, J' + 1 < wCode.length → blkAt J' = none →
      lk J' = K → K.isF = true → s.pc = Host.addrOf (k + J') →
      DrainWalk.oneStep wCode J' (Pool.tAt .r12 8 o) (aS J' (Pool.tAt .r12 8 o)) = true →
      (aS J' (Pool.tAt .r12 8 o)).mem = [⟨0, 0, 8, v⟩] → reg s.data .r12 = recOf L s + BitVec.ofInt 64 (-o) →
      keepAs K.regs (aS J' (Pool.tAt .r12 8 o)) (Pool.tAt .r12 8 o) = true →
      LoopOk L m0 s ∧ CntFact L K s ∧ PlaceFact L K s ∧ phOf K s = some p ∧ LoopTh L tb s ∧
        (x64ClsB L k m0 Rx O).rem s = loopRem K s ∧ (x64ClsB L k m0 Rx O).wk s = true ∧
        l.pc = Host.addrOf (k + J' + 1) ∧ Gen.Off x64Rd P.Trk es ∧ LoopOk L m0 l ∧
        recOf L l = recOf L s ∧ (∀ r ∈ K.regs, reg l.data r = reg s.data r) ∧
        (∀ o ∈ K.fro, ∀ j < 8, l.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
          s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) ∧
        Match (Pool.envA { s.data with dmem := m } (recOf L s) 8) (aS J' (Pool.tAt .r12 8 o)) l.data ∧
        ∃ c, WordAt s.data.dmem (recOf L s) 8 c ∧
          (Sym.load 0 0 8).eval (Pool.envA { s.data with dmem := m } (recOf L s) 8) = BitVec.ofNat 64 c ∧
          WordAt l.data.dmem (recOf L l) 8 ((v.eval (Pool.envA { s.data with dmem := m } (recOf L s) 8)).toNat) := by
    intro J' o v K hJ' hb hK hF hpc' hok hmem ha hkp
    obtain ⟨-, hlo, hc, hpf, hpo, hth, hrems, hwks⟩ := facts_atB hp (by omega) hb (hK ▸ hF) hpc' hph hsm
    rw [hK] at hc hpf hpo hrems
    have hwf := Pool.envA_wf (m := { s.data with dmem := m }) hcm.1 hcm.2
    have hm0 : Match (Pool.envA { s.data with dmem := m } (recOf L s) 8) (Pool.tAt .r12 8 o) { s.data with dmem := m } :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨ha, trivial⟩ trivial trivial trivial
    have hw : wrIn (aS J' (Pool.tAt .r12 8 o)) 8 = true := by unfold wrIn; rw [hmem]; rfl
    obtain ⟨⟨hs, hpcl⟩, hout, hes⟩ := acc_moves hpc' hnl (Pool.acc_at (m := { s.data with dmem := m }) hp hok ha hcm.1 hcm.2 (by decide))
      (fun st h ↦ envA_out hwf.toWFRo h.1 hw) hmv
    have hr : ∀ r ∈ K.regs, reg l.data r = reg s.data r := fun r hr ↦ by
      have hk := List.all_eq_true.1 hkp r hr
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hk
      obtain ⟨he, v', hv'⟩ := hk
      exact (hs.regs r v' (he.trans hv')).trans (hm0.regs r v' hv').symm
    have hap := fun q hq ↦ cnt_apart hlay hth (q := q) hq
    have hag : ∀ q, x64Pv L tb q → ¬ InRange (recOf L s) 8 q → l.data.dmem.get? q = s.data.dmem.get? q :=
      fun q hq hx ↦ (hout q hx).trans (hsm.2 q hq)
    have hfrb : ∀ j < 72, l.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 j) =
        s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 j) := fun j hj ↦
      hag _ (frame_pv hth hj) fun hx ↦ (hap _ hx).2.1 (inRange_add _ hj (by omega))
    have hfr : ∀ o, o + 8 ≤ 72 → ∀ j < 8, l.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hfrb _ (by omega)
    have hsp : rspOf l.data = rspOf s.data := hr .rsp (by simp [LK.regs])
    have hmap : Mapped l.data.dmem (rspOf l.data) 72 := fun j hj ↦ by
      rw [hsp, hfrb j hj]; exact hlo.2.2.2.2.1 j hj
    obtain ⟨hokl, hrec, -⟩ := ok_keepP (X := InRange (recOf L s) 8) hlay hth (fun r h ↦ hr r (baseR_sub r h))
      (fun q hq _ hx ↦ hag q hq hx) (fun i hi htb q hx ↦ (hap q hx).2.2 i hi htb)
      (fun o ho ↦ hfr o (by simp at ho; omega)) hmap hlo
    obtain ⟨c, hc'⟩ : ∃ c, WordAt s.data.dmem (recOf L s) 8 c := by
      unfold CntFact at hc; split at hc <;> exact ⟨_, hc.choose_spec.1⟩
    have hcm' : WordAt m (recOf L s) 8 c :=
      wordAt_of_agree (fun j hj ↦ (hsm.2 _ (hap _ (inRange_add _ hj (by omega))).1)) hc'
    refine ⟨hlo, hc, hpf, hpo, hth, hrems, hwks, hpcl, fun e he x ⟨y, hy, hyx⟩ ↦ hyx ▸ hpt _
        (hap _ (hes e he y hy)).1, hokl, hrec, hr,
      fun o ho ↦ hfr o (by cases K <;> simp [LK.fro] at ho <;> omega), hs, c, hc', ?_, ?_⟩
    · exact DrainWalk.load_word (env := Pool.envA { s.data with dmem := m } (recOf L s) 8) (r := 0) (o := 0)
        (by show WordAt m (recOf L s + BitVec.ofNat 64 0) 8 c; rw [BitVec.add_zero]; exact hcm')
    · rw [hrec]
      have := LibcWitness.wordAt_of_write hs (r := 0) (b := recOf L s) (sz := 8) rfl (o := 0) (n := 8) (by decide)
        (v := v) (fun i hi ↦ by rw [hmem]; simp [findWrite, hi]) (x := (v.eval _).toNat) (Nat.mod_eq_of_lt ((BitVec.isLt _).trans_eq (by norm_num)))
      rwa [BitVec.add_zero] at this
  have hcnt : ∀ {K : LK} {c : Nat} {lo hi' : Nat}, CntFact L K s → WordAt s.data.dmem (recOf L s) 8 c →
      (K.inc = true → 2 ≤ c ∧ c < cntCap + 1) ∧ (K.inc = false → 1 ≤ c ∧ c < cntCap) := by
    intro K c _ _ hc hw
    unfold CntFact at hc
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [h, ↓reduceIte] at hc
      obtain ⟨c', hw', h1, h2⟩ := hc
      rw [LibcWitness.WordAt.eq hw hw']; exact ⟨h1, h2⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨c', hw', h1, h2⟩ := hc
      rw [LibcWitness.WordAt.eq hw hw']; exact ⟨h1, h2⟩
  have hcap : cntCap + 1 < 2 ^ 64 := by unfold cntCap; norm_num
  rcases hJ with rfl | rfl
  · -- `lock inc` (83): one reference more
    have hpf0 : PlaceFact L .idleC s := by
      obtain ⟨-, -, -, hpf, -⟩ := facts_atB hp (by omega) hb83 (by rw [hk83]; rfl) hpc hph hsm
      rwa [hk83] at hpf
    obtain ⟨hlo, hc, hpf, hpo, hth, hrems, hwks, hpcl, hoff, hokl, hrec, hr, hfw, -, c, hc', hld, hwl⟩ :=
      common (by omega) hb83 hk83 rfl hpc hok83 hm83 (by
        rw [hpf0.2, show BitVec.ofInt 64 (-(-16 : Int)) = 16#64 by decide]) hkp83
    obtain ⟨-, hlt⟩ := hcnt (lo := 0) (hi' := 0) hc hc'
    obtain ⟨h1, h2⟩ := hlt rfl
    have hv : ((Sym.bin .add .W64 (.load 0 0 8) (.lit 1)).eval
        (Pool.envA { s.data with dmem := m } (recOf L s) 8)).toNat = c + 1 := by
      have hld' : Env.load (Pool.envA { s.data with dmem := m } (recOf L s) 8) 0 0 8 = BitVec.ofNat 64 c := hld
      simp only [Sym.eval, add64, hld', BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hv] at hwl
    obtain ⟨k1, k2, k3⟩ := place_keep (K := .idleC) hr (fun f hf ↦ by simp [LK.fls] at hf) hfw hrec hpf
    have hux : UX L m0 84 l := by intro x hx; rw [hu84] at hx; cases hx
    exact ev_landB hp h84 hb84 (by rw [hk84]; rfl) (phOf_cases hpo) hpcl hux hokl (by
        rw [hk84]; exact ⟨c + 1, hwl, by omega, by omega⟩) (by rw [hk84]; exact k1)
      (by rw [hk84]; exact k2.trans hpo) (by rw [hk84, hrems]; exact k3) hwks hoff
  · -- `lock dec` (89): one reference less, ZF clear
    have hpf0 : PlaceFact L (.park 0) s := by
      obtain ⟨-, -, -, hpf, -⟩ := facts_atB hp (by omega) hb89 (by rw [hk89]; rfl) hpc hph hsm
      rwa [hk89] at hpf
    obtain ⟨hlo, hc, hpf, hpo, hth, hrems, hwks, hpcl, hoff, hokl, hrec, hr, hfw, hs, c, hc', hld, hwl⟩ :=
      common (by omega) hb89 hk89 rfl hpc hok89 hm89 (by rw [hpf0.1]; simp) hkp89
    obtain ⟨hlt, -⟩ := hcnt (lo := 0) (hi' := 0) hc hc'
    obtain ⟨h1, h2⟩ := hlt rfl
    have hv : ((Sym.bin .sub .W64 (.load 0 0 8) (.lit 1)).eval
        (Pool.envA { s.data with dmem := m } (recOf L s) 8)).toNat = c - 1 := by
      have hld' : Env.load (Pool.envA { s.data with dmem := m } (recOf L s) 8) 0 0 8 = BitVec.ofNat 64 c := hld
      simp only [Sym.eval, BinOp.apply, low, ext, BitVec.setWidth_eq, hld', BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [hv] at hwl
    have hz : l.data.status.zf = false := by
      rw [hs.flags.2.1 _ hz89]
      simp only [SBool.eval, Sym.eval, CmpOp.apply, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      have hld' : Env.load (Pool.envA { s.data with dmem := m } (recOf L s) 8) 0 0 8 = BitVec.ofNat 64 c := hld
      have hw64 : Width.W64.bits = 64 := rfl
      simp only [low, BitVec.setWidth_eq, BinOp.apply, ext, hld', BitVec.toNat_sub, BitVec.toNat_ofNat, hw64] at this
      omega
    have hux : UX L m0 90 l := by intro x hx; rw [hu90] at hx; cases hx
    have hsp : rspOf l.data = rspOf s.data := hr .rsp (by simp [LK.regs])
    exact ev_landB hp h90 hb90 (by rw [hk90]; rfl) (phOf_cases hpo) hpcl hux hokl (by
        rw [hk90]; exact ⟨c - 1, hwl, by omega, by omega⟩) (by rw [hk90]; exact hz)
      (by rw [hk90]; exact hpo) (by
        rw [hk90, hrems]; show frRem l = frRem s; unfold frRem; rw [hsp]
        exact wordOf_congr fun j hj ↦ hfw 64 (by simp [LK.fro]) j hj) hwks hoff

end


/-! ## The count's overflow branch -/

/-- The register-only step at 84 (`jle` to the `ud2`'s label), its registers and flags kept. -/
def ovfS : SState := ((opAt wCode 84 (init [])).map (·.1)).getD (init [])

theorem ovf_ok : (∃ c lab, opAt wCode 84 (init []) = some (ovfS, .cond c lab) ∧ labelIdx lab = some 282) ∧
    allRegs.all (fun r ↦ ovfS.reg r == some (.reg r)) = true ∧ ovfS.mem = [] ∧
    85 < wCode.length ∧ blkAt 84 = none ∧ blkAt 85 = none ∧ blkAt 282 = none ∧ lk 84 = .idleC2 ∧ lk 85 = .idleC2 ∧
    lk 282 = .stopIS ∧ ux 85 = [] ∧ ux 282 = [] ∧ 282 < wCode.length := by
  refine ⟨?_, by decide +kernel⟩
  have h : (match opAt wCode 84 (init []) with
      | some (S, .cond _ lab) => S == ovfS && labelIdx lab == some 282
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i S c lab hq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨c, lab, h.1 ▸ hq, h.2⟩
  · cases h

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`Classified.ev` at the count's overflow branch** (84), on `x64ClsB`: to 85, the place's facts kept, or to the
`ud2` of the overflow (282, `stopIS`), which reads `idle` at `LoopOk`; registers and memory kept. -/
theorem ev_ovf (hp : Placed wCode k) {P : Gen.Site} {tb : BitVec 64} {gs gs' : G} {s l : MachineState}
    {m : DataMem} {es : List Ent} {p : Ph} (hpc : s.pc = Host.addrOf (k + 84)) (hnl : ¬ lib s.pc)
    (hph : (x64ClsB L k m0 Rx O).ph s = some p) (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨⟨c, lab, hq, hlab⟩, hregs, -, h85, hb84, hb85, hb282, hk84, hk85, hk282, hu85, hu282, h282⟩ := ovf_ok
  obtain ⟨-, hlo, hc, hpf, hpo, hth, hrems, hwks⟩ :=
    facts_atB hp (by omega) hb84 (by rw [hk84]; rfl) hpc hph hsm
  obtain ⟨hm, hpcl, hmem, hes⟩ := reg_moves hp hq (fun _ h ↦ by cases h) hpc hnl hmv
  have hr : ∀ r, reg l.data r = reg s.data r := fun r ↦ by
    have := List.all_eq_true.1 hregs r (mem_allRegs r)
    exact hm.regs r _ (beq_iff_eq.1 this)
  have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    (hmem q).trans (hsm.2 q hq)
  have hoff : Gen.Off x64Rd P.Trk es := fun e he x ⟨y, hy, _⟩ ↦ (hes e he y hy).elim
  rw [hk84] at hc hpf hpo hrems
  simp only [PcOk] at hpcl
  split at hpcl
  · -- to the `ud2`: `stopIS` reads `idle` at `LoopOk`
    have hpcl' : l.pc = Host.addrOf (k + 282) := hpcl.trans (Placed.label hp (labelIdx_spec hlab))
    have hokl : LoopOk L m0 l := loopOk_of hlo hth (hr _) (hr _) (hr _) (hr _) (hr .rsp) hag
    obtain ⟨hph2, hrem2, hwk2, -⟩ := ph_atB (L := L) (m0 := m0) (Rx := Rx) (O := O) hp h282 hpcl'
    simp only [hb282] at hph2
    have hux : UX L m0 282 l := by intro x hx; rw [hu282] at hx; cases hx
    have hp' : p = .idle := by simp only [phOf] at hpo; cases hpo; rfl
    subst hp'
    refine ⟨by rw [hwk2, hwks], hoff, .inl ⟨?_, ?_⟩⟩
    · rw [hph2]; unfold loopPhT; simp only [hux, ↓reduceIte, hk282, loopPh, hokl.2.1, hokl]
    · rw [hrem2, hrems, hk282]; simp only [loopRem, hr]
  · -- to 85: the place's facts kept
    obtain ⟨k1, k2, k3, k4, k5⟩ := facts_keep (K := .idleC2) hth (fun r _ ↦ hr r)
      (fun f hf ↦ by simp [LK.fls] at hf) hag hlo hc hpf
    have hux : UX L m0 85 l := by intro x hx; rw [hu85] at hx; cases hx
    exact ev_landB hp h85 hb85 (by rw [hk85]; rfl) (phOf_cases hpo) hpcl hux k1 (by rw [hk85]; exact k2)
      (by rw [hk85]; exact k3) (by rw [hk85, k4, hpo]) (by rw [hk85, k5, hrems]) hwks hoff

end


/-! ## The locked steps on pool words: the join (201) and the exit (205) -/

/-- The exit's address, `384(%r14)`. -/
def exitAddr : AddrExpr := { base := some (.reg .r14), idx := none, disp := .int64 384 }

theorem exit_ok : wCode[205]? = some (.instr (.regular .W64 .W64 (.lock .inc exitAddr))) ∧ 206 < wCode.length ∧
    blkAt 205 = none ∧ blkAt 206 = none ∧ lk 205 = .exit ∧ lk 206 = .idle12 ∧ ux 206 = [] ∧
    DrainWalk.oneStep wCode 205 (Pool.tAt .r14 8 384) (aS 205 (Pool.tAt .r14 8 384)) = true ∧
    (aS 205 (Pool.tAt .r14 8 384)).mem = [⟨0, 0, 8, .bin .add .W64 (.load 0 0 8) (.lit 1)⟩] ∧
    keepAs (LK.regs .exit) (aS 205 (Pool.tAt .r14 8 384)) (Pool.tAt .r14 8 384) = true ∧
    202 < wCode.length ∧ blkAt 201 = none ∧ blkAt 202 = none ∧ lk 201 = .gatedJ ∧ lk 202 = .gatedT ∧
    ux 202 = [] := by decide +kernel

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`Classified.ev` at the join** (201, `lock cmpxchgq %rcx, 256(%r14)`, `ev_join201` on `x64ClsB`), at `gated`:
where the entry word held RAX (not closed) it holds RAX + 1 and the worker is at `take`; else memory is as it was and
the worker stays `gated`. Named premises: the entry word is mapped in the view and off the thread's private bytes. -/
theorem ev_join (hp : Placed wCode k) (hnw : NoWrap L.p poolBytes) {P : Gen.Site} (hent : P.ent = Pool.entryAt L.p)
    {tb : BitVec 64} {gs gs' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + 201)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hmap : Mapped m (Pool.entryAt L.p) 8) (hpe : ∀ q, InRange (Pool.entryAt L.p) 8 q → ¬ x64Pv L tb q)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h202, hb201, hb202, hk201, hk202, hu202⟩ := exit_ok
  obtain ⟨-, hok, hcnt, hpf, hpo, hth, hrem1, hwk1⟩ :=
    facts_atB hp (by omega) hb201 (by rw [hk201]; rfl) hpc hph hsm
  rw [hk201] at hcnt hpf hpo hrem1
  obtain ⟨hrax, hrcx⟩ := hpf
  replace hcnt : CntIn L 1 cntCap s := hcnt
  cases hpo
  obtain ⟨hl, hd⟩ := List.getElem?_eq_some_iff.1 Pool.joinD_at
  have hj : Host.prog[k + 201]? = some Pool.joinD := hd ▸ List.isInfixAt_iff_getElem?.1 hp.1 201 hl
  have hdir : (arch lib Call Spawn).direct s := .inl (Pool.flushAt_lock hj hpc)
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + 201)⟩ := by simp [view, hpc]
  have hst := stepS_of_step1Acc (Pool.join201 (m := { s.data with dmem := m }) hp (p := L.p) hok.1 hnw hmap)
  have hpost := hmv.2 (fun _ x ↦ x.1.pc = Host.addrOf (k + 201 + 1) ∧ x.1.data.df = s.data.df ∧
      ((wordOf m (Pool.entryAt L.p) 8 = (reg s.data .rax).toNat ∧ x.1.data.status.zf = true ∧
          (∀ r, reg x.1.data r = reg s.data r) ∧ SameOutside m x.1.data.dmem (InRange (Pool.entryAt L.p) 8) ∧
          WordAt x.1.data.dmem (Pool.entryAt L.p) 8 (reg s.data .rcx).toNat) ∨
        (wordOf m (Pool.entryAt L.p) 8 ≠ (reg s.data .rax).toNat ∧ x.1.data.status.zf = false ∧
          x.1.data.dmem = m ∧ reg x.1.data .rax = BitVec.ofNat 64 (wordOf m (Pool.entryAt L.p) 8) ∧
          ∀ r, r ≠ .rax → reg x.1.data r = reg s.data r))) (.inr ⟨hnl, by
    change stepS Host.exe (view s m) _
    rw [hv]
    exact stepS.mono (fun st _ _ h _ _ ↦ h.1) hst⟩)
  obtain ⟨hpc', -, hcase⟩ := hpost
  replace hpc' : l.pc = Host.addrOf (k + 202) := hpc'
  have hvw : (arch lib Call Spawn).view m es = l.data.dmem := moves_view hmv
  obtain ⟨hph2, hrem2, hwk2, -⟩ := ph_atB (L := L) (m0 := m0) (Rx := Rx) (O := O) hp h202 hpc'
  simp only [hb202] at hph2
  have hux : UX L m0 202 l := by intro x hx; rw [hu202] at hx; cases hx
  have hphl : (x64ClsB L k m0 Rx O).ph l = loopPh L m0 .gatedT l := by
    rw [hph2]; unfold loopPhT; simp only [hux, ↓reduceIte, hk202]
  simp only [Gen.Ev, Gen.Keep]
  rw [hphl, hrem2, hk202, hrem1]
  have hwdE : ∀ d : DataMem, Gen.wd (fun q ↦ d.get? q) P.ent = wordOf d (Pool.entryAt L.p) 8 := fun d ↦ by
    rw [hent]; exact wdN_wordOf d _ 8
  rcases hcase with ⟨hw, hz, hr, hso, hwl⟩ | ⟨-, hz, hdm, -, hr⟩
  · -- the join: the entry word one more, at `take`
    have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ by
      rw [hso q fun h ↦ hpe q h hq]; exact hsm.2 q hq
    have hokl : LoopOk L m0 l := loopOk_of hok hth (hr _) (hr _) (hr _) (hr _) (hr .rsp) hag
    have hcntl : CntIn L 1 cntCap l := cntIn_of hcnt hth (hr .rsp) hag
    refine ⟨⟨by simp only [loopRem, hr], by rw [hwk2, hwk1]⟩, .inr ⟨?_, hdir, ?_, fun x _ hx ↦ ?_, ?_⟩⟩
    · rw [loopPh_of (k := .gatedT) ⟨by decide, by decide, by decide⟩ ⟨hokl, hcntl, trivial⟩]; simp [phOf]; exact hz
    · change ¬ Gen.Closed (Gen.wd (fun q ↦ m.get? q) P.ent)
      rw [hwdE, hw]; exact Nat.not_le.mpr hrax
    · show ((arch lib Call Spawn).view m es).get? x = m.get? x
      rw [hvw]; exact hso x (by rw [hent] at hx; exact hx)
    · change Gen.wd (fun q ↦ ((arch lib Call Spawn).view m es).get? q) P.ent = _
      rw [hvw, hwdE, show Gen.wd (x64Rd.byte m) P.ent = _ from hwdE m, hwl.2, hw, hrcx, BitVec.toNat_add]
      have : (reg s.data .rax).toNat + 1 < 2 ^ 64 := by unfold Gen.closedBit at hrax; omega
      simp only [BitVec.toNat_ofNat]
      rw [Nat.one_mod_eq_one.mpr (by norm_num), Nat.mod_eq_of_lt this]
  · -- a failed join: memory as it was, still `gated`
    have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ by
      rw [hdm]; exact hsm.2 q hq
    have hokl : LoopOk L m0 l := loopOk_of hok hth (hr _ (by decide)) (hr _ (by decide)) (hr _ (by decide))
      (hr _ (by decide)) (hr .rsp (by decide)) hag
    have hcntl : CntIn L 1 cntCap l := cntIn_of hcnt hth (hr .rsp (by decide)) hag
    refine ⟨⟨by simp only [loopRem, hr .r12 (by decide)], by rw [hwk2, hwk1]⟩, .inl ⟨.inl ?_, .inr ⟨hdir, ?_⟩⟩⟩
    · rw [loopPh_of (k := .gatedT) ⟨by decide, by decide, by decide⟩ ⟨hokl, hcntl, trivial⟩]; simp [phOf]; exact hz
    · intro x _; show ((arch lib Call Spawn).view m es).get? x = m.get? x; rw [hvw, hdm]

/-- **`Classified.ev` at the exit** (205, `lock incq 384(%r14)`), at `exit`: the exit counter one more, the worker
`idle` (206, R12 the generation it remembers). Named premises: the counter is the site's `exi`, mapped in the view,
off the thread's private bytes. -/
theorem ev_exit (hp : Placed wCode k) (hnw : NoWrap L.p poolBytes) {P : Gen.Site} (hexi : P.exi = L.p + 384#64)
    {tb : BitVec 64} {gs gs' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + 205)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hmap : Mapped m (L.p + 384#64) 8) (hpe : ∀ q, InRange (L.p + 384#64) 8 q → ¬ x64Pv L tb q)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨h205, h206, hb205, hb206, hk205, hk206, hu206, hok, hmem, hkp, -⟩ := exit_ok
  obtain ⟨-, hlo, hcnt, -, hpo, hth, hrem1, hwk1⟩ :=
    facts_atB hp (by omega) hb205 (by rw [hk205]; rfl) hpc hph hsm
  rw [hk205] at hcnt hpo hrem1
  replace hcnt : CntIn L 1 cntCap s := hcnt
  cases hpo
  obtain ⟨hl, hd⟩ := List.getElem?_eq_some_iff.1 h205
  have hj : Host.prog[k + 205]? = some (.instr (.regular .W64 .W64 (.lock .inc exitAddr))) :=
    hd ▸ List.isInfixAt_iff_getElem?.1 hp.1 205 hl
  have hdir : (arch lib Call Spawn).direct s := .inl (Pool.flushAt_lock hj hpc)
  have hnw8 : (L.p + 384#64).toNat + 8 ≤ 2 ^ 64 := by unfold NoWrap poolBytes at hnw; bv_omega
  have hwf := Pool.envA_wf (m := { s.data with dmem := m }) hmap hnw8
  have ha : reg { s.data with dmem := m } .r14 = L.p + 384#64 + BitVec.ofInt 64 (-(384 : Int)) := by
    show reg s.data .r14 = _
    rw [hlo.1, BitVec.add_assoc, show (384#64 : BitVec 64) + BitVec.ofInt 64 (-(384 : Int)) = 0#64 by decide,
      BitVec.add_zero]
  have hm0 : Match (Pool.envA { s.data with dmem := m } (L.p + 384#64) 8) (Pool.tAt .r14 8 384)
      { s.data with dmem := m } := match_ofMachine ⟨rfl, trivial⟩ ⟨ha, trivial⟩ trivial trivial trivial
  have hw : wrIn (aS 205 (Pool.tAt .r14 8 384)) 8 = true := by unfold wrIn; rw [hmem]; rfl
  obtain ⟨⟨hs, hpc'⟩, hout, -⟩ := acc_moves hpc hnl
    (Pool.acc_at (m := { s.data with dmem := m }) hp hok ha hmap hnw8 (by decide))
    (fun st h ↦ envA_out hwf.toWFRo h.1 hw) hmv
  have hr : ∀ r ∈ LK.regs .exit, reg l.data r = reg s.data r := fun r hr ↦ by
    have hk := List.all_eq_true.1 hkp r hr
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hk
    obtain ⟨he, v', hv'⟩ := hk
    exact (hs.regs r v' (he.trans hv')).trans (hm0.regs r v' hv').symm
  have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    (hout q fun h ↦ hpe q h hq).trans (hsm.2 q hq)
  have hokl : LoopOk L m0 l := loopOk_of hlo hth (hr _ (by simp [LK.regs])) (hr _ (by simp [LK.regs]))
    (hr _ (by simp [LK.regs])) (hr _ (by simp [LK.regs])) (hr .rsp (by simp [LK.regs])) hag
  have hcntl : CntIn L 1 cntCap l := cntIn_of hcnt hth (hr .rsp (by simp [LK.regs])) hag
  have hvw : (arch lib Call Spawn).view m es = l.data.dmem := moves_view hmv
  obtain ⟨hph2, hrem2, hwk2, -⟩ := ph_atB (L := L) (m0 := m0) (Rx := Rx) (O := O) hp h206 hpc'
  simp only [hb206] at hph2
  have hux : UX L m0 206 l := by intro x hx; rw [hu206] at hx; cases hx
  have hwdX : ∀ d : DataMem, Gen.wd (fun q ↦ d.get? q) P.exi = wordOf d (L.p + 384#64) 8 := fun d ↦ by
    rw [hexi]; exact wdN_wordOf d _ 8
  -- the counter's new word
  have hc0 : (Sym.load 0 0 8).eval (Pool.envA { s.data with dmem := m } (L.p + 384#64) 8) =
      BitVec.ofNat 64 (wordOf m (L.p + 384#64) 8) :=
    DrainWalk.load_word (env := Pool.envA { s.data with dmem := m } (L.p + 384#64) 8) (r := 0) (o := 0)
      (by show WordAt m (L.p + 384#64 + BitVec.ofNat 64 0) 8 _; rw [BitVec.add_zero]; exact ⟨hmap, rfl⟩)
  have hwlG : ∀ v : Sym, (aS 205 (Pool.tAt .r14 8 384)).mem = [⟨0, 0, 8, v⟩] → WordAt l.data.dmem (L.p + 384#64) 8
      ((v.eval (Pool.envA { s.data with dmem := m } (L.p + 384#64) 8)).toNat) := fun v hv ↦ by
    have := LibcWitness.wordAt_of_write hs (r := 0) (b := L.p + 384#64) (sz := 8) rfl (o := 0) (n := 8) (by decide)
      (v := v) (fun i hi ↦ by rw [hv]; simp [findWrite, hi]) (x := (v.eval _).toNat)
      (Nat.mod_eq_of_lt ((BitVec.isLt _).trans_eq (by norm_num)))
    rwa [BitVec.add_zero] at this
  have hwl := hwlG _ hmem
  have hv : ((Sym.bin .add .W64 (.load 0 0 8) (.lit 1)).eval
      (Pool.envA { s.data with dmem := m } (L.p + 384#64) 8)).toNat = (wordOf m (L.p + 384#64) 8 + 1) % 2 ^ 64 := by
    have hc0' : Env.load (Pool.envA { s.data with dmem := m } (L.p + 384#64) 8) 0 0 8 =
        BitVec.ofNat 64 (wordOf m (L.p + 384#64) 8) := hc0
    have hlt := wordOf_lt_pow m (L.p + 384#64) 8
    simp only [Sym.eval, add64, hc0', BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : wordOf m (L.p + 384#64) 8 < 2 ^ 64)]
  rw [hv] at hwl
  refine ⟨⟨by rw [hrem2, hk206, hrem1]; simp only [loopRem, hr .r12 (by simp [LK.regs])], by rw [hwk2, hwk1]⟩,
    .inr ⟨?_, hdir, fun x _ hx ↦ ?_, ?_⟩⟩
  · rw [hph2]; unfold loopPhT; simp only [hux, ↓reduceIte, hk206]
    rw [loopPh_of (k := .idle12) ⟨by decide, by decide, by decide⟩ ⟨hokl, hcntl, trivial⟩]; rfl
  · show ((arch lib Call Spawn).view m es).get? x = m.get? x
    rw [hvw]; exact hout x (by rw [hexi] at hx; exact hx)
  · change Gen.wd (fun q ↦ ((arch lib Call Spawn).view m es).get? q) P.exi = _
    rw [hvw, hwdX, show Gen.wd (x64Rd.byte m) P.exi = _ from hwdX m, hwl.2]

end

end ProverAsm.Threads.Inv
