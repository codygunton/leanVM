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

end ProverAsm.Threads.Inv
