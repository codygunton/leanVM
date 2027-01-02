import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WCalls

/-!
# `Classified.ev` over W, one theorem (`ev_W`)

Every instruction of the workers' loop at a phase (`LK.ph`), and every alignment padding there that the layout gives
bytes, is one of the kinds (`w_cover`, decided): a block's step (`ev_blk`), a register-only directive
(`ev_keepB`), the padding (`ev_nop`), a load of a pool word (`ev_pload`), a private load (`ev_rload`), the `xchg` of
the parked byte (`ev_xchg`), the parker's state (`ev_parker`), the count (`ev_count`), the count's overflow branch
(`ev_ovf`), the join (`ev_join`), the exit (`ev_exit`), a call (`ev_call`) or the `ud2` (`ev_ud2`). **`ev_W`**: the
move of a thread there is its phase's `Ev` on `x64ClsB`.

Named premises, collected: the layout's and the site's (`WPrem`), and what the moving state's view maps (`WMove`).
The start's places (`LK.start`) are the start's (`ClassifyStart`), not W's.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

/-- **Every directive of W at a phase is one of the kinds.** -/
theorem w_cover : ∀ J < wCode.length, (instrAt wCode J || isAlign J) = true → (lk J).ph = true →
    (blkStep J || keepOk J || nops.contains J || pLoads.any (·.1 == J) || rLoads.any (·.1 == J) ||
      xchgs.any (·.1 == J) || J == 86 || J == 154 || J == 83 || J == 89 || J == 84 || J == 201 || J == 205 ||
      wCalls.any (·.J == J) || J == 283) = true := by decide +kernel

section
variable [Host]

/-- **The layout's and the site's premises of `ev_W`.** -/
structure WPrem (L : PoolLayout) (k : Nat) (m0 : DataMem) (O : Gen.Cls MachineState) (P : Gen.Site)
    (tb : BitVec 64) : Prop where
  hp : Placed wCode k
  nw : NoWrap L.p poolBytes
  m0 : Mapped m0 (L.p + BitVec.ofNat 64 poolWorkers) 16
  wp : WordAt m0 (L.p + BitVec.ofNat 64 poolWorkers) 8 L.wp.toNat
  lay : LayoutApart L
  stk : ∀ s : MachineState, LoopTh L tb s → FrOk L (rspOf s.data)
  pt : ∀ x, x64Pv L tb x → ¬ P.Trk x
  gen : P.gen = L.p
  ent : P.ent = Pool.entryAt L.p
  exi : P.exi = L.p + 384#64
  pe : ∀ q, InRange (Pool.entryAt L.p) 8 q → ¬ x64Pv L tb q
  px : ∀ q, InRange (L.p + 384#64) 8 q → ¬ x64Pv L tb q
  oc : OCalls O k
  cal : ∀ c ∈ wCalls, loopIdx k (Kraken.label! c.callee) = none

/-- **What the view `m` of a move from `s` maps**: the pool's words, the workers' parked bytes and parker words,
the count, the 8 bytes below the frame, the bytes a private load reads. -/
structure WMove (L : PoolLayout) (k : Nat) (P : Gen.Site) (tb : BitVec 64) (m : DataMem) (s : MachineState) :
    Prop where
  pool : Mapped m (L.p + BitVec.ofNat 64 0) 8 ∧ Mapped m (L.p + BitVec.ofNat 64 256) 8 ∧
    Mapped m (Pool.entryAt L.p) 8 ∧ Mapped m (L.p + 384#64) 8
  slot : ∀ w, 0 < w → w < L.T → Mapped m (parkedAt L w) 1 ∧ (parkedAt L w).toNat + 1 ≤ 2 ^ 64 ∧
    ∀ q, InRange (parkedAt L w) 1 q → ¬ x64Pv L tb q ∧ ¬ P.Trk q
  pwk : ∀ w, 0 < w → w < L.T → Mapped m (L.record w + 40#64) 4 ∧ (L.record w + 40#64).toNat + 4 ≤ 2 ^ 64 ∧
    ∀ q, InRange (L.record w + 40#64) 4 q → ¬ x64Pv L tb q ∧ ¬ P.Trk q
  cnt : Mapped m (recOf L s) 8 ∧ (recOf L s).toNat + 8 ≤ 2 ^ 64
  below : Mapped m (rspOf s.data - 8#64) 8 ∧ (rspOf s.data - 8#64).toNat + 8 ≤ 2 ^ 64 ∧
    ∀ q, InRange (rspOf s.data - 8#64) 8 q → x64Pv L tb q
  rl : ∀ x ∈ rLoads, s.pc = Host.addrOf (k + x.1) →
    Mapped m (reg s.data x.2.1) x.2.2.1 ∧ (reg s.data x.2.1).toNat + x.2.2.1 ≤ 2 ^ 64

variable {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`Classified.ev` over W** on `x64ClsB`: a move of a thread at an instruction of the loop at a phase, or at its
alignment padding where the layout gives it bytes, is its phase's `Ev`. -/
theorem ev_W {P : Gen.Site} {tb : BitVec 64} (H : WPrem L k m0 O P tb) {J : Nat} (hJ : J < wCode.length)
    (hi : instrAt wCode J = true ∨ isAlign J = true ∧ 0 < Host.layout.size (k + J)) (hph' : (lk J).ph = true)
    {gs gs' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hro : Gen.RoAg x64Rd (x64ClsB L k m0 Rx O) ((x64ClsB L k m0 Rx O).roOf p) m) (hM : WMove L k P tb m s)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  have hcov := w_cover J hJ (by rcases hi with h | ⟨h, -⟩ <;> simp [h]) hph'
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcov
  rcases hcov with ((((((((((((((hb | hk) | hn) | ⟨⟨J', o, g, w⟩, hr, rfl⟩) | ⟨⟨J', r, n, g, w⟩, hr, rfl⟩) |
    ⟨⟨J', b, i⟩, hr, rfl⟩) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨c, hc, rfl⟩) | rfl
  · obtain ⟨b, hbm, hb1⟩ := List.any_eq_true.1 hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
    exact ev_blk H.hp H.nw H.m0 H.wp H.lay hbm hb1.1 hb1.2 H.stk H.pt hpc hnl hph hsm hro hmv
  · by_cases hb : blkStep J = true
    · obtain ⟨b, hbm, hb1⟩ := List.any_eq_true.1 hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
      exact ev_blk H.hp H.nw H.m0 H.wp H.lay hbm hb1.1 hb1.2 H.stk H.pt hpc hnl hph hsm hro hmv
    · exact ev_keepB H.hp hk (by simpa using hb) hpc hnl hph hsm hmv
  · have hn' : J ∈ nops := by simpa using hn
    obtain ⟨hal, -⟩ := nops_ok J hn'
    rcases hi with h | ⟨-, hz⟩
    · rw [instrAt_align hal] at h; cases h
    · exact ev_nop H.hp hn' hz hpc hnl hph hsm hmv
  · exact ev_pload H.hp H.nw H.gen hr hpc hnl hph hsm (by
      have ho : o = 0 ∨ o = 256 := by simp [pLoads] at hr; omega
      rcases ho with rfl | rfl
      · exact hM.pool.1
      · exact hM.pool.2.1) hmv
  · exact ev_rload H.hp hr hpc hnl hph hsm (hM.rl _ hr hpc).1 (hM.rl _ hr hpc).2 hmv
  · exact ev_xchg H.hp hr hpc hnl hph hsm hM.slot hmv
  · exact ev_parker H.hp (.inl rfl) hpc hnl hph hsm hM.pwk hmv
  · exact ev_parker H.hp (.inr rfl) hpc hnl hph hsm hM.pwk hmv
  · exact ev_count H.hp H.lay (.inl rfl) H.pt hpc hnl hph hsm hM.cnt hmv
  · exact ev_count H.hp H.lay (.inr rfl) H.pt hpc hnl hph hsm hM.cnt hmv
  · exact ev_ovf H.hp hpc hnl hph hsm hmv
  · exact ev_join H.hp H.nw H.ent hpc hnl hph hsm hM.pool.2.2.1 H.pe hmv
  · exact ev_exit H.hp H.nw H.exi hpc hnl hph hsm hM.pool.2.2.2 H.px hmv
  · exact ev_call H.hp hc H.oc H.cal H.pt hpc hnl hph hsm hM.below hmv
  · exact ev_ud2 H.hp hpc hnl hmv

end

end ProverAsm.Threads.Inv
