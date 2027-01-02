import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WKinds

/-!
# `Classified.ev` at W's writes of bytes other than the loop frame, by kind, on `x64ClsB`

- `acc_moves`: a step that reads and writes only the `n` bytes at `a` (`Pool.acc_at`, `acc_flag`, `cas154`) is,
  on `X64.arch`, a move to its end whose memory off those bytes is the view's and whose entries name only them.
- `ev_npw`: **a write of bytes that are neither the thread's private bytes nor tracked**, the footprint of the place
  kept, to a place of the same kind: the facts carry, the entries are off the tracked bytes, the phase stays. Its
  kinds: **the `xchg` of the parked byte** (`ev_xchg`, 75 and 102: the worker's byte in the array, `[rax+8*rdx+16]`)
  and **the parker's state** (`ev_parker`, 86 `lock dec` and 154 `lock cmpxchg`: the 4 bytes at the record's `+40`).

Named premises, the layout's: the bytes written are mapped in the view, do not wrap, and are neither private nor
tracked (`hslot`, `hpwk`, per worker).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

/-- The writes of `S` lie in the first `n` bytes of region 0. -/
def wrIn (S : SState) (n : Nat) : Bool := S.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ n)

/-- The registers `rs` as in `S0`. -/
def keepAs (rs : List Reg64) (S S0 : SState) : Bool := rs.all fun x ↦ S.reg x == S0.reg x && (S0.reg x).isSome

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **Off the written bytes memory is the view's.** -/
theorem envA_out {d : MachineData} {a : BitVec 64} {n : Nat} {S : SState} {st : MachineData}
    (hwf : (Pool.envA d a n).WFRo) (hs : Match (Pool.envA d a n) S st) (hw : wrIn S n = true) :
    ∀ q, ¬ InRange a n q → st.dmem.get? q = d.dmem.get? q := by
  intro q hq
  refine hs.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hr, h1, h2⟩ ↦ hq ?_
  have := List.all_eq_true.1 hw w hw'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨h0, hle⟩ := this
  rw [h0] at hr
  simp only [Pool.envA, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  simp only [InRange]; bv_omega

/-- **A step confined to the `n` bytes at `a`**, on `X64.arch`: its end, memory off those bytes the view's, the
entries on them. -/
theorem acc_moves {J : Nat} {a : BitVec 64} {n : Nat} {post : MachineState → Prop} {tb : BitVec 64} {g g' : G}
    {s l : MachineState} {m : DataMem} {es : List Ent} (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc)
    (hst : step1Acc (InRange a n) (InRange a n) Host.exe ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ post)
    (hmo : ∀ st, post st → ∀ q, ¬ InRange a n q → st.data.dmem.get? q = m.get? q)
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    post l ∧ (∀ q, ¬ InRange a n q → l.data.dmem.get? q = m.get? q) ∧ ∀ e ∈ es, ∀ y ∈ e.bytes, InRange a n y.1 := by
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ := by simp [view, hpc]
  have h1 := stepS_of_step1Acc hst
  rw [← hv] at h1
  have hp : post l := hmv.2 (fun _ y ↦ post y.1) (.inr ⟨hnl, stepS.mono (fun st _ _ h _ _ ↦ h.1) h1⟩)
  have hq := quiet_moves (Trk := fun q ↦ ¬ InRange a n q) hnl (stepS.mono (fun st _ ws h ↦
    ⟨fun sp hsp q hq hn ↦ hn (h.2 sp hsp q (mem_addrs hq).1 (mem_addrs hq).2), fun q hq ↦ hmo st h.1 q hq⟩) h1) hmv
  exact ⟨hp, hmo l hp, fun e he y hy ↦ Classical.byContradiction (hq e he y hy)⟩

/-- **`Classified.ev` at a write of bytes neither private nor tracked** (`n` at `a`), the footprint of the place and
its flags kept (`keepAs`), to a place of the same kind with no atoms. -/
theorem ev_npw (hp : Placed wCode k) {J : Nat} (hJ1 : J + 1 < wCode.length) (hb : blkAt J = none)
    (hb1 : blkAt (J + 1) = none) (hF : (lk J).isF = true) (hlk : lk (J + 1) = lk J) (hfl : (lk J).fls = [])
    (hux1 : ux (J + 1) = []) {P : Gen.Site} {a : BitVec 64} {n : Nat} {S0 : SState} {Ss : List SState}
    (hSs : ∀ S ∈ Ss, wrIn S n = true ∧ keepAs (lk J).regs S S0 = true)
    {tb : BitVec 64} {gs gs' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hwf : (Pool.envA { s.data with dmem := m } a n).WFRo)
    (hm0 : Match (Pool.envA { s.data with dmem := m } a n) S0 { s.data with dmem := m })
    (hst : step1Acc (InRange a n) (InRange a n) Host.exe ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ fun st ↦
      (∃ S ∈ Ss, Match (Pool.envA { s.data with dmem := m } a n) S st.data) ∧ st.pc = Host.addrOf (k + J + 1))
    (hX : ∀ q, InRange a n q → ¬ x64Pv L tb q ∧ ¬ P.Trk q)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨-, hlo, hc, hpf, hpo, hth, hrems, hwks⟩ := facts_atB hp (by omega) hb hF hpc hph hsm
  obtain ⟨⟨⟨S, hS, hs⟩, hpc'⟩, hout, hes⟩ := acc_moves hpc hnl hst (fun st ⟨⟨S, hS, hs⟩, _⟩ ↦
    envA_out hwf hs (hSs S hS).1) hmv
  have hr : ∀ x ∈ (lk J).regs, reg l.data x = reg s.data x := fun x hx ↦ by
    have hk := List.all_eq_true.1 (hSs S hS).2 x hx
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hk
    obtain ⟨he, v, hv⟩ := hk
    exact (hs.regs x v (he.trans hv)).trans (hm0.regs x v hv).symm
  have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦
    (hout q fun h ↦ (hX q h).1 hq).trans (hsm.2 q hq)
  obtain ⟨k1, k2, k3, k4, k5⟩ := facts_keep (K := lk J) hth hr (fun f hf ↦ by rw [hfl] at hf; cases hf) hag hlo
    hc hpf
  have hux' : UX L m0 (J + 1) l := by intro x hx; rw [hux1] at hx; cases hx
  exact ev_landB hp hJ1 hb1 (hlk ▸ hF) (phOf_cases hpo) hpc' hux' k1 (hlk ▸ k2) (hlk ▸ k3) (by rw [hlk, k4, hpo])
    (by rw [hlk, k5, hrems]) hwks fun e he x ⟨y, hy, hyx⟩ ↦ hyx ▸ (hX _ (hes e he y hy)).2

end

/-! ## The `xchg` of the parked byte -/

/-- The walk's state after the `xchg` at `J`, the byte at `b + 8 i + 16` alone. -/
def xS (J : Nat) (b i : Reg64) : SState :=
  ((stepD (wCode[J]?.getD (.label "")) (Pool.tFlag b i)).map (·.1)).getD (init [])

/-- **The `xchg`s of the parked byte**: the directive, the array's register, the index's. -/
def xchgs : List (Nat × Reg64 × Reg64) := [(75, .rax, .rdx), (102, .rcx, .rsi)]

theorem xchgs_ok : ∀ x ∈ xchgs, x.1 + 1 < wCode.length ∧ blkAt x.1 = none ∧ blkAt (x.1 + 1) = none ∧
    lk x.1 = .idleR ∧ lk (x.1 + 1) = .idleR ∧ ux (x.1 + 1) = [] ∧
    (ux x.1 = [.raxWp, .rdxF56] ∧ x.2.1 = .rax ∧ x.2.2 = .rdx ∨ ux x.1 = [.rcxWp, .rsiF56] ∧ x.2.1 = .rcx ∧
      x.2.2 = .rsi) ∧
    DrainWalk.oneStep wCode x.1 (Pool.tFlag x.2.1 x.2.2) (xS x.1 x.2.1 x.2.2) = true ∧
    mkAdd64 (mkAdd64 (.reg x.2.1) (mkBin .mul .W64 (.reg x.2.2) (.lit 8))) (.lit 16) =
      .bin .add .W64 (.bin .add .W64 (.reg x.2.1) (.bin .mul .W64 (.reg x.2.2) (.lit 8))) (.lit 16) ∧
    wrIn (xS x.1 x.2.1 x.2.2) 1 = true ∧ keepAs (LK.regs .idleR) (xS x.1 x.2.1 x.2.2) (Pool.tFlag x.2.1 x.2.2) = true :=
  by decide +kernel

/-- The parked byte of worker `i`: `[wp + 8 · 3i + 16]`. -/
def parkedAt (L : PoolLayout) (i : Nat) : BitVec 64 := L.wp + BitVec.ofNat 64 (3 * i) * 8#64 + 16#64

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`Classified.ev` at the `xchg` of the parked byte** (`xchgs`: 75 sets it, 102 clears it), on `x64ClsB`: the
worker's byte in the array (its number three times in `[rsp+56]`, the array in RAX or RCX). Named premise: the byte
is mapped in the view, does not wrap, and is neither private nor tracked (`hslot`). -/
theorem ev_xchg (hp : Placed wCode k) {P : Gen.Site} {J : Nat} {b i : Reg64} (hr : (J, b, i) ∈ xchgs)
    {tb : BitVec 64} {gs gs' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hslot : ∀ w, 0 < w → w < L.T → Mapped m (parkedAt L w) 1 ∧ (parkedAt L w).toNat + 1 ≤ 2 ^ 64 ∧
      ∀ q, InRange (parkedAt L w) 1 q → ¬ x64Pv L tb q ∧ ¬ P.Trk q)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨hJ1, hb, hb1, hK, hK', hux1, hat, hok, hsym, hw, hkeep⟩ := xchgs_ok _ hr
  have hF : (lk J).isF = true := by rw [hK]; rfl
  obtain ⟨hux, -, -, -, -, hth, -⟩ := facts_atB hp (by omega) hb hF hpc hph hsm
  obtain ⟨w, hw0, hwT, htb, -, -, -, h56⟩ := id hth
  -- the byte's address: the array, three times the worker's number
  have hadr : reg s.data b + reg s.data i * 8#64 + 16#64 = parkedAt L w := by
    have key : reg s.data b = L.wp ∧ WordAt s.data.dmem (rspOf s.data + 56#64) 8 (reg s.data i).toNat := by
      rcases hat with ⟨hu, rfl, rfl⟩ | ⟨hu, rfl, rfl⟩
      · exact ⟨hux .raxWp (by rw [hu]; simp), hux .rdxF56 (by rw [hu]; simp)⟩
      · exact ⟨hux .rcxWp (by rw [hu]; simp), hux .rsiF56 (by rw [hu]; simp)⟩
    have hi : reg s.data i = BitVec.ofNat 64 (3 * w) := by
      rw [← key.2.2.symm.trans h56.2]; simp
    rw [key.1, hi]; rfl
  obtain ⟨hmap, hnw, hX⟩ := hslot w hw0 hwT
  have hwf := Pool.envA_wf (m := { s.data with dmem := m }) hmap hnw
  exact ev_npw hp hJ1 hb hb1 hF (by rw [hK', hK]) (by rw [hK]; rfl) hux1 (S0 := Pool.tFlag b i) (Ss := [xS J b i])
    (fun S hS ↦ by rw [List.mem_singleton.1 hS]; exact ⟨hw, by rw [hK]; exact hkeep⟩) hpc hnl hph hsm hwf.toWFRo
    (match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
        rw [hsym]
        show ((((reg s.data b).setWidth 64 + (((reg s.data i).setWidth 64 * (8#64 : BitVec 64).setWidth 64).setWidth 64 :
          BitVec 64).setWidth 64).setWidth 64 : BitVec 64).setWidth 64 + (16#64 : BitVec 64).setWidth 64).setWidth 64 =
          parkedAt L w + BitVec.ofInt 64 0
        simp only [BitVec.setWidth_eq, hadr, BitVec.ofInt_ofNat, BitVec.add_zero], trivial⟩)
    ((Pool.acc_flag hp hok hsym (m := { s.data with dmem := m }) hadr hmap hnw).post fun st h ↦
      ⟨⟨_, List.mem_singleton_self _, h.1⟩, h.2⟩) hX hmv
end

/-! ## The parker's state -/

/-- The walk's state after directive `J` from `S0`. -/
def aS (J : Nat) (S0 : SState) : SState := ((stepD (wCode[J]?.getD (.label "")) S0).map (·.1)).getD (init [])

theorem parker_ok : (86 + 1 < wCode.length ∧ blkAt 86 = none ∧ blkAt 87 = none ∧ lk 86 = .idleH ∧ lk 87 = .idleH ∧
      ux 87 = [] ∧ DrainWalk.oneStep wCode 86 (Pool.tAt .r12 4 40) (aS 86 (Pool.tAt .r12 4 40)) = true ∧
      wrIn (aS 86 (Pool.tAt .r12 4 40)) 4 = true ∧
      keepAs (LK.regs .idleH) (aS 86 (Pool.tAt .r12 4 40)) (Pool.tAt .r12 4 40) = true) ∧
    (154 + 1 < wCode.length ∧ blkAt 154 = none ∧ blkAt 155 = none ∧ lk 154 = .park 1 ∧ lk 155 = .park 1 ∧
      ux 155 = [] ∧ wrIn Pool.casPR.1 4 = true ∧ wrIn Pool.casPR.2.1 4 = true ∧
      keepAs (LK.regs (.park 1)) Pool.casPR.1 (Pool.tAt .r13 4 0) = true ∧
      keepAs (LK.regs (.park 1)) Pool.casPR.2.1 (Pool.tAt .r13 4 0) = true) := by decide +kernel

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`Classified.ev` at a step on the parker's state** (the 4 bytes at the record's `+40`: 86 `lock dec` at
`idleH`, R12 the record; 154 `lock cmpxchg` at `park 1`, R13 the parker word), on `x64ClsB`. Named premise: the bytes
are mapped in the view, do not wrap, and are neither private nor tracked (`hpwk`). -/
theorem ev_parker (hp : Placed wCode k) {P : Gen.Site} {J : Nat} (hJ : J = 86 ∨ J = 154) {tb : BitVec 64}
    {gs gs' : G} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hpwk : ∀ w, 0 < w → w < L.T → Mapped m (L.record w + 40#64) 4 ∧ (L.record w + 40#64).toNat + 4 ≤ 2 ^ 64 ∧
      ∀ q, InRange (L.record w + 40#64) 4 q → ¬ x64Pv L tb q ∧ ¬ P.Trk q)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨⟨hJ86, hb86, hb87, hk86, hk87, hu87, hok86, hw86, hkp86⟩,
    ⟨hJ154, hb154, hb155, hk154, hk155, hu155, hw1, hw2, hkp1, hkp2⟩⟩ := parker_ok
  rcases hJ with rfl | rfl
  · have hF : (lk 86).isF = true := by rw [hk86]; rfl
    obtain ⟨-, -, -, hpf, -, hth, -⟩ := facts_atB hp (by omega) hb86 hF hpc hph hsm
    obtain ⟨w, hw0, hwT, -, hrw⟩ := recOf_th hth
    obtain ⟨hmap, hnw, hX⟩ := hpwk w hw0 hwT
    have h12 : reg s.data .r12 = L.record w := by rw [hk86] at hpf; exact hpf.2.trans hrw
    have ha : reg { s.data with dmem := m } .r12 = L.record w + 40#64 + BitVec.ofInt 64 (-40) := by
      show reg s.data .r12 = _
      rw [h12, show BitVec.ofInt 64 (-40) = -40#64 by decide]; bv_omega
    exact ev_npw hp hJ86 hb86 hb87 hF (by rw [hk87, hk86]) (by rw [hk86]; rfl) hu87
      (S0 := Pool.tAt .r12 4 40) (Ss := [aS 86 (Pool.tAt .r12 4 40)]) (fun S hS ↦ by
        rw [List.mem_singleton.1 hS]; exact ⟨hw86, by rw [hk86]; exact hkp86⟩) hpc hnl hph hsm
      (Pool.envA_wf hmap hnw).toWFRo (match_ofMachine ⟨rfl, trivial⟩ ⟨ha, trivial⟩ trivial trivial trivial)
      ((Pool.acc_at hp hok86 ha hmap hnw (by decide)).post fun st h ↦ ⟨⟨_, List.mem_singleton_self _, h.1⟩, h.2⟩)
      hX hmv
  · have hF : (lk 154).isF = true := by rw [hk154]; rfl
    obtain ⟨-, -, -, hpf, -, hth, -⟩ := facts_atB hp (by omega) hb154 hF hpc hph hsm
    obtain ⟨w, hw0, hwT, -, hrw⟩ := recOf_th hth
    obtain ⟨hmap, hnw, hX⟩ := hpwk w hw0 hwT
    have h13 : reg s.data .r13 = L.record w + 40#64 := by rw [hk154] at hpf; rw [hpf.2.1 le_rfl, hrw]
    have ha : reg { s.data with dmem := m } .r13 = L.record w + 40#64 := h13
    exact ev_npw hp hJ154 hb154 hb155 hF (by rw [hk155, hk154]) (by rw [hk154]; rfl) hu155
      (S0 := Pool.tAt .r13 4 0) (Ss := [Pool.casPR.1, Pool.casPR.2.1]) (fun S hS ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        rcases hS with rfl | rfl
        · exact ⟨hw1, by rw [hk154]; exact hkp1⟩
        · exact ⟨hw2, by rw [hk154]; exact hkp2⟩) hpc hnl hph hsm
      (Pool.envA_wf hmap hnw).toWFRo (match_ofMachine ⟨rfl, trivial⟩ ⟨by
        show reg s.data .r13 = L.record w + 40#64 + BitVec.ofInt 64 (-((0 : Int))); rw [h13]; simp, trivial⟩
        trivial trivial trivial)
      ((Pool.cas154 hp ha hmap hnw).post fun st h ↦ ⟨by
        rcases h.1 with h1 | h1
        · exact ⟨_, List.mem_cons_self, h1⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h1⟩, h.2⟩) hX hmv

end

end ProverAsm.Threads.Inv
