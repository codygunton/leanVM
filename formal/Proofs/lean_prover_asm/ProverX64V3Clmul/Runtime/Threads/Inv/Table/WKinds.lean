import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WCover

/-!
# `Classified.ev` at W's accesses of other bytes than the loop frame, by kind, on `x64ClsB`

Each kind is one lemma; its instances are the rows of a decided table.

- **A load of a pool word** (`ev_pload`, rows `pLoads`: 63, 76, 103, 191, 207 the generation, 195 the entry word):
  one step from any view in which the word is data (`Pool.word_load`, `Pool.word_nowr`): the register takes the
  word, nothing else changes, nothing is written. Where the register is not read at the next place (`stay`: 76, 195)
  the place's facts carry over; where it is R12 at a load of the generation from `idle` (`pick`: 63, 103, 191, 207),
  the worker stays `idle` if it read the remembered generation and goes to `gated` with what it read otherwise (the
  protocol's arm, `ev_load63`'s argument).

Named premises, the layout's and the site's: the loop's directive is not the library's (`hnl`); the word is mapped in
the view (`hmap`; a load from unmapped memory has no step in Kraken's semantics, a lemma owed); the pool does not wrap
(`hnw`); the generation is the pool's first word (`hgen`).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

/-! ## The loads of pool words -/

/-- The walk's state after the load at `J` of the pool word at offset `o`, from `tWord o` (writable) and from
`tWordRo o` (read-only). -/
def pS (J o : Nat) : SState := ((stepD (wCode[J]?.getD (.label "")) (Pool.tWord o)).map (·.1)).getD (init [])
def pSR (J o : Nat) : SState := ((stepD (wCode[J]?.getD (.label "")) (Pool.tWordRo o)).map (·.1)).getD (init [])

/-- How the next place reads a load's register: not at all (`stay`), or the generation picks the phase (`pick`). -/
inductive PL where
  | stay | pick
  deriving DecidableEq

/-- **The loads of pool words**: the directive, the word's offset, the register, how the next place reads it. -/
def pLoads : List (Nat × Nat × Reg64 × PL) :=
  [(63, 0, .r12, .pick), (76, 0, .rax, .stay), (103, 0, .r12, .pick), (191, 0, .r12, .pick),
   (195, 256, .rax, .stay), (207, 0, .r12, .pick)]

/-- The places before and after a load: outside the blocks, read through facts, no atoms; at `stay` the next of the
same kind, its footprint off the register and of no flag; at `pick` from `idle` or `idleR` to the load's reading. -/
def plOk (J : Nat) (g : Reg64) : PL → Bool
  | .stay => lk (J + 1) == lk J && (lk J).regs.all (fun x ↦ !decide (x = g)) && (lk J).fls.isEmpty
  | .pick => decide (g = .r12) && (lk J == .idle && lk (J + 1) == .idleG || lk J == .idleR && lk (J + 1) == .idleGR)

/-- The registers but `g` as in `S0`. -/
def restAs (S S0 : SState) (g : Reg64) : Bool := allRegs.all fun x ↦ decide (x = g) || S.reg x == S0.reg x

theorem pLoads_ok : ∀ r ∈ pLoads, r.1 + 1 < wCode.length ∧ blkAt r.1 = none ∧ blkAt (r.1 + 1) = none ∧
    (lk r.1).isF = true ∧ ux r.1 = [] ∧ ux (r.1 + 1) = [] ∧ r.2.1 + 8 ≤ poolBytes ∧
    BitVec.ofNat 64 r.2.1 + BitVec.ofInt 64 (-(r.2.1 : Int)) = 0#64 ∧
    DrainWalk.oneStep wCode r.1 (Pool.tWord r.2.1) (pS r.1 r.2.1) = true ∧
    (pS r.1 r.2.1).reg r.2.2.1 = some (.load 0 0 8) ∧ (pS r.1 r.2.1).mem = [] ∧
    restAs (pS r.1 r.2.1) (Pool.tWord r.2.1) r.2.2.1 = true ∧
    DrainWalk.oneStep wCode r.1 (Pool.tWordRo r.2.1) (pSR r.1 r.2.1) = true ∧
    plOk r.1 r.2.2.1 r.2.2.2 = true ∧ (r.2.2.2 = .pick → r.2.1 = 0) := by decide +kernel

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The place facts at a directive outside the blocks, at a phase**: its table's, the state its thread's. -/
theorem facts_atB (hp : Placed wCode k) {J : Nat} (hJ : J < wCode.length) (hb : blkAt J = none)
    (hF : (lk J).isF = true) {tb : BitVec 64} {s : MachineState} {m : DataMem} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + J)) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s) :
    UX L m0 J s ∧ LoopOk L m0 s ∧ CntFact L (lk J) s ∧ PlaceFact L (lk J) s ∧ phOf (lk J) s = some p ∧
      LoopTh L tb s ∧ (x64ClsB L k m0 Rx O).rem s = loopRem (lk J) s ∧ (x64ClsB L k m0 Rx O).wk s = true := by
  obtain ⟨hphs, hrems, hwks, hths⟩ := ph_atB (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJ hpc
  have hph' := hph
  simp only [hb] at hphs
  rw [hphs] at hph'
  obtain ⟨hux, hlo, hc, hpf, hpo⟩ := facts_of hF hph'
  exact ⟨hux, hlo, hc, hpf, hpo, hths tb (hsm.1 (by rw [hph]; simp)) (fun h ↦ by rw [h] at hF; cases hF)
    (fun h ↦ by rw [h] at hF; cases hF), hrems, hwks⟩

/-- **A move from a place outside the blocks to one outside the blocks at the same phase**, its facts there, its
entries off the tracked bytes: that phase's `Ev`. -/
theorem ev_landB (hp : Placed wCode k) {J' : Nat} (hJ' : J' < wCode.length) (hb' : blkAt J' = none)
    (hF' : (lk J').isF = true) {P : Gen.Site} {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hp4 : p = .idle ∨ p = .gated ∨ p = .take ∨ p = .exit) (hpcl : l.pc = Host.addrOf (k + J'))
    (hux : UX L m0 J' l) (hlo : LoopOk L m0 l) (hc : CntFact L (lk J') l) (hpf : PlaceFact L (lk J') l)
    (hpo : phOf (lk J') l = some p) (hrem : loopRem (lk J') l = (x64ClsB L k m0 Rx O).rem s)
    (hwk : (x64ClsB L k m0 Rx O).wk s = true) (hoff : Gen.Off x64Rd P.Trk es) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨hph2, hrem2, hwk2, -⟩ := ph_atB (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJ' hpcl
  simp only [hb'] at hph2
  refine ev_stay hp4 ?_ (by rw [hrem2, hrem]) (by rw [hwk2, hwk]) hoff
  rw [hph2]
  unfold loopPhT
  simp only [hux, ↓reduceIte]
  rw [loopPh_of (LK.factual_of hF') ⟨hlo, hc, hpf⟩, hpo]

/-- **`Classified.ev` at a load of a pool word** (`pLoads`), on `x64ClsB`. -/
theorem ev_pload (hp : Placed wCode k) (hnw : NoWrap L.p poolBytes) {P : Gen.Site} (hgen : P.gen = L.p)
    {J o : Nat} {g : Reg64} {w : PL} (hr : (J, o, g, w) ∈ pLoads) {tb : BitVec 64} {gs gs' : G}
    {s l : MachineState} {m : DataMem} {es : List Ent} {p : Ph}
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s) (hmap : Mapped m (L.p + BitVec.ofNat 64 o) 8)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨hJ1, hb, hb1, hF, hux0, hux1, ho, hz, hok1, hg, hmem, hrest, hokR, hland, ho0⟩ := pLoads_ok _ hr
  replace hrest : ∀ x, x ≠ g → (pS J o).reg x = (Pool.tWord o).reg x := fun x hx ↦ by
    have := List.all_eq_true.1 hrest x (mem_allRegs x)
    simpa [hx] using this
  obtain ⟨-, hlo, hc, hpf, hpo, hth, hrems, hwks⟩ :=
    facts_atB hp (by omega) hb hF hpc hph hsm
  -- the load: the register the word of the view, nothing written
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ := by simp [view, hpc]
  have hst := stepS_of_step1Acc (DrainWalk.allAcc_and
    (Pool.word_load (m := { s.data with dmem := m }) hp ho hz hok1 hg hmem hrest hlo.1 hnw hmap)
    (Pool.word_nowr (m := { s.data with dmem := m }) hp ho hz hokR hlo.1 hnw hmap))
  obtain ⟨hpc', hdm, -, hg', hr'⟩ : l.pc = Host.addrOf (k + J + 1) ∧ l.data.dmem = m ∧ l.data.df = s.data.df ∧
      reg l.data g = BitVec.ofNat 64 (wordOf m (L.p + BitVec.ofNat 64 o) 8) ∧
      ∀ r, r ≠ g → reg l.data r = reg s.data r := by
    refine hmv.2 (fun _ x ↦ x.1.pc = Host.addrOf (k + J + 1) ∧ x.1.data.dmem = m ∧ x.1.data.df = s.data.df ∧
      reg x.1.data g = BitVec.ofNat 64 (wordOf m (L.p + BitVec.ofNat 64 o) 8) ∧
      ∀ r, r ≠ g → reg x.1.data r = reg s.data r) (.inr ⟨hnl, ?_⟩)
    change stepS Host.exe (view s m) _
    rw [hv]
    exact stepS.mono (fun st _ _ h _ _ ↦ h.1.1) hst
  have hent : ∀ e ∈ es, ∀ x ∈ e.bytes, ¬ P.Trk x.1 := quiet_moves hnl (by
    rw [hv]
    exact stepS.mono (fun st _ ws h ↦ ⟨fun sp hs a ha _ ↦ (h.2 sp hs a (mem_addrs ha).1 (mem_addrs ha).2).2,
      fun a _ ↦ by rw [h.1.1.2.1]⟩) hst) hmv
  have hoff : Gen.Off x64Rd P.Trk es := fun e he x ⟨y, hy, hyx⟩ ↦ hyx ▸ hent e he y hy
  have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ by
    rw [hdm]; exact hsm.2 q hq
  have hux' : UX L m0 (J + 1) l := by intro a ha; rw [hux1] at ha; cases ha
  cases w with
  | stay =>
    simp only [plOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hland
    obtain ⟨⟨hlk, hng⟩, hfl⟩ := hland
    obtain ⟨k1, k2, k3, k4, k5⟩ := facts_keep (K := lk J) hth (fun r hr ↦ hr' r fun h ↦ hng r hr h)
      (fun f hf ↦ by rw [hfl] at hf; cases hf) hag hlo hc hpf
    exact ev_landB hp hJ1 hb1 (hlk ▸ hF) (phOf_cases hpo) hpc' hux' k1 (hlk ▸ k2) (hlk ▸ k3) (by rw [hlk, k4, hpo])
      (by rw [hlk, k5, hrems]) hwks hoff
  | pick =>
    obtain rfl := ho0 rfl
    simp only [plOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hland
    obtain ⟨rfl, hk⟩ := hland
    -- the facts `LoopOk` and the count's, the frame word `FrR`, carried
    have hokl : LoopOk L m0 l := loopOk_of hlo hth (hr' .r14 (by decide)) (hr' .r15 (by decide))
      (hr' .rbx (by decide)) (hr' .rbp (by decide)) (hr' .rsp (by decide)) hag
    have h13 : reg l.data .r13 = reg s.data .r13 := hr' .r13 (by decide)
    have hwd : Gen.wd (x64Rd.byte m) P.gen = wordOf m (L.p + BitVec.ofNat 64 0) 8 := by
      have h0 : L.p + BitVec.ofNat 64 0 = L.p := by simp
      rw [hgen, h0]; exact wdN_wordOf m L.p 8
    have hlt : wordOf m (L.p + BitVec.ofNat 64 0) 8 < 2 ^ 64 := (wordOf_lt_pow m _ 8).trans_eq (by norm_num)
    obtain ⟨hph2, hrem2, hwk2, -⟩ := ph_atB (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJ1 hpc'
    simp only [hb1] at hph2
    have hu : UX L m0 (J + 1) l := hux'
    -- the phase the load picks, its remembered generation
    have hpick : ∀ {K K' : LK}, lk J = K → lk (J + 1) = K' → loopRem K s = (reg s.data .r13).toNat →
        phOf K s = some .idle → (K' = .idleG ∨ K' = .idleGR) → CntFact L K' l → PlaceFact L K' l →
        Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
      intro K K' hK hK' hremK hphK hK'g hc' hpf'
      rw [hK] at hpo; rw [hphK] at hpo; cases hpo
      have hF' : K'.isF = true := by rcases hK'g with rfl | rfl <;> rfl
      refine ⟨by rw [hwk2, hwks], hoff, ?_⟩
      rw [hph2, hrem2, hrems, hK, hK', hremK, hwd]
      unfold loopPhT
      simp only [hu, ↓reduceIte]
      rw [hK', loopPh_of (LK.factual_of hF') ⟨hokl, hc', hpf'⟩]
      have hphO : phOf K' l = some (if reg l.data .r12 = reg l.data .r13 then .idle else .gated) := by
        rcases hK'g with rfl | rfl <;> rfl
      have hremO : loopRem K' l = (if reg l.data .r12 = reg l.data .r13 then reg l.data .r13
          else reg l.data .r12).toNat := by rcases hK'g with rfl | rfl <;> rfl
      rw [hphO, hremO, h13, hg']
      by_cases heq : BitVec.ofNat 64 (wordOf m (L.p + BitVec.ofNat 64 0) 8) = reg s.data .r13
      · simp only [heq, ↓reduceIte, true_and]
        exact .inl trivial
      · simp only [heq, ↓reduceIte]
        refine .inr ⟨trivial, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt], fun h ↦ heq ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact h
    have hcnt : CntIn L 1 cntCap l := by
      rcases hk with ⟨hK, -⟩ | ⟨hK, -⟩ <;>
      · have hc' := hc; rw [hK] at hc'
        exact cntIn_of hc' hth (hr' .rsp (by decide)) hag
    rcases hk with ⟨hK, hK'⟩ | ⟨hK, hK'⟩
    · exact hpick hK hK' rfl rfl (.inl rfl) hcnt trivial
    · have hfr : FrR s := by rw [hK] at hpf; exact hpf
      exact hpick hK hK' rfl rfl (.inr rfl) hcnt fun _ ↦
        frR_of hfr hth h13 (hr' .rsp (by decide)) hag

end

/-! ## Private loads -/

/-- The walk's state after the access at `J` through `r` of `n` bytes, from `Pool.tAt r n 0` (writable) and from
`Pool.tAtRo r n 0` (read-only). -/
def rS (J : Nat) (r : Reg64) (n : Nat) : SState :=
  ((stepD (wCode[J]?.getD (.label "")) (Pool.tAt r n 0)).map (·.1)).getD (init [])
def rSR (J : Nat) (r : Reg64) (n : Nat) : SState :=
  ((stepD (wCode[J]?.getD (.label "")) (Pool.tAtRo r n 0)).map (·.1)).getD (init [])

/-- How the next place reads a private load's register: not at all (`stay`), or `CURRENT`, the record's `+16`
(`cur`: 80). -/
inductive RL where
  | stay | cur
  deriving DecidableEq

/-- **The private loads**: the directive, the address's register, the width, the register loaded, how the next place
reads it. 80 `CURRENT` (its thread-local word), 160 the parker's state, 177 `errno` (a `cmp`). -/
def rLoads : List (Nat × Reg64 × Nat × Reg64 × RL) :=
  [(80, .rax, 8, .r12, .cur), (160, .r13, 4, .rax, .stay), (177, .rax, 4, .rax, .stay)]

/-- The places around a private load. -/
def rlOk (J : Nat) (r : Reg64) (n : Nat) (g : Reg64) : RL → Bool
  | .stay => lk (J + 1) == lk J && (lk J).regs.all (fun x ↦ !decide (x = g)) && (lk J).fls.isEmpty && ux J == []
  | .cur => lk J == .idleR && lk (J + 1) == .idleC && decide (g = .r12) && decide (r = .rax) && n == 8 &&
      ux J == [.raxF16] && (rS J r n).reg .r12 == some (.load 0 0 8)

theorem rLoads_ok : ∀ x ∈ rLoads, x.1 + 1 < wCode.length ∧ blkAt x.1 = none ∧ blkAt (x.1 + 1) = none ∧
    (lk x.1).isF = true ∧ ux (x.1 + 1) = [] ∧ x.2.2.1 < 2 ^ 64 ∧
    DrainWalk.oneStep wCode x.1 (Pool.tAt x.2.1 x.2.2.1 0) (rS x.1 x.2.1 x.2.2.1) = true ∧
    (rS x.1 x.2.1 x.2.2.1).mem = [] ∧ restAs (rS x.1 x.2.1 x.2.2.1) (Pool.tAt x.2.1 x.2.2.1 0) x.2.2.2.1 = true ∧
    DrainWalk.oneStep wCode x.1 (Pool.tAtRo x.2.1 x.2.2.1 0) (rSR x.1 x.2.1 x.2.2.1) = true ∧
    rlOk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = true := by decide +kernel

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
  {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **`Classified.ev` at a private load** (`rLoads`), on `x64ClsB`: it writes nothing; where the next place does not
read the register its facts carry, at `CURRENT`'s load R12 takes the record's `+16` (`LoopOk`, RAX the frame word
`[rsp+16]`, the thread-locals the thread's). Named premise: the bytes read are mapped in the view and do not wrap
(`hmap`, `hnwr`). -/
theorem ev_rload (hp : Placed wCode k) {P : Gen.Site} {J n : Nat} {r g : Reg64} {w : RL}
    (hr : (J, r, n, g, w) ∈ rLoads) {tb : BitVec 64} {gs gs' : G} {s l : MachineState} {m : DataMem}
    {es : List Ent} {p : Ph} (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc)
    (hph : (x64ClsB L k m0 Rx O).ph s = some p) (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hmap : Mapped m (reg s.data r) n) (hnwr : (reg s.data r).toNat + n ≤ 2 ^ 64)
    (hmv : Moves (arch lib Call Spawn) tb gs (s, m) gs' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨hJ1, hb, hb1, hF, hux1, hn, hok1, hmem, hrest, hokR, hland⟩ := rLoads_ok _ hr
  replace hrest : ∀ x, x ≠ g → (rS J r n).reg x = (Pool.tAt r n 0).reg x := fun x hx ↦ by
    have := List.all_eq_true.1 hrest x (mem_allRegs x)
    simpa [hx] using this
  obtain ⟨hux, hlo, hc, hpf, hpo, hth, hrems, hwks⟩ := facts_atB hp (by omega) hb hF hpc hph hsm
  -- the access: the bytes at the register's address alone, nothing written
  set a := reg s.data r
  have ha : reg { s.data with dmem := m } r = a + BitVec.ofInt 64 (-(0 : Int)) := by simp [a]
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ := by simp [view, hpc]
  have hst := stepS_of_step1Acc (DrainWalk.allAcc_and (Pool.acc_at hp hok1 ha hmap hnwr hn)
    (Pool.acc_nowr hp hokR ha hmap hnwr))
  have hwf := Pool.envA_wf (m := { s.data with dmem := m }) hmap hnwr
  have hm0 : Match (Pool.envA { s.data with dmem := m } a n) (Pool.tAt r n 0) { s.data with dmem := m } :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨ha, trivial⟩ trivial trivial trivial
  obtain ⟨hs, hpc'⟩ : Match (Pool.envA { s.data with dmem := m } a n) (rS J r n) l.data ∧
      l.pc = Host.addrOf (k + J + 1) := by
    refine hmv.2 (fun _ x ↦ Match (Pool.envA { s.data with dmem := m } a n) (rS J r n) x.1.data ∧
      x.1.pc = Host.addrOf (k + J + 1)) (.inr ⟨hnl, ?_⟩)
    change stepS Host.exe (view s m) _
    rw [hv]
    exact stepS.mono (fun st _ _ h _ _ ↦ h.1.1) hst
  have hdm : l.data.dmem = m := hs.dmem_eq hwf hmem
  have hr' : ∀ x, x ≠ g → reg l.data x = reg s.data x := fun x hx ↦ by
    obtain ⟨v, hv⟩ : ∃ v, (Pool.tAt r n 0).reg x = some v := by cases x <;> exact ⟨_, rfl⟩
    exact (hs.regs x v ((hrest x hx).trans hv)).trans (hm0.regs x v hv).symm
  have hoff : Gen.Off x64Rd P.Trk es := fun e he x ⟨y, hy, hyx⟩ ↦ by
    have := quiet_moves (Trk := fun _ ↦ True) hnl (by
      rw [hv]
      exact stepS.mono (fun st _ ws h ↦ ⟨fun sp hsp q hq _ ↦ (h.2 sp hsp q (mem_addrs hq).1 (mem_addrs hq).2).2,
        fun q _ ↦ by rw [(h.1.1.1).dmem_eq hwf hmem]; rfl⟩) hst) hmv e he y hy
    exact (this trivial).elim
  have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ by
    rw [hdm]; exact hsm.2 q hq
  have hux' : UX L m0 (J + 1) l := by intro x hx; rw [hux1] at hx; cases hx
  cases w with
  | stay =>
    simp only [rlOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hland
    obtain ⟨⟨⟨hlk, hng⟩, hfl⟩, -⟩ := hland
    obtain ⟨k1, k2, k3, k4, k5⟩ := facts_keep (K := lk J) hth (fun x hx ↦ hr' x fun h ↦ hng x hx h)
      (fun f hf ↦ by rw [hfl] at hf; cases hf) hag hlo hc hpf
    exact ev_landB hp hJ1 hb1 (hlk ▸ hF) (phOf_cases hpo) hpc' hux' k1 (hlk ▸ k2) (hlk ▸ k3) (by rw [hlk, k4, hpo])
      (by rw [hlk, k5, hrems]) hwks hoff
  | cur =>
    simp only [rlOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hland
    obtain ⟨⟨⟨⟨⟨⟨hK, hK'⟩, rfl⟩, rfl⟩, rfl⟩, hu80⟩, h12⟩ := hland
    have hsp : rspOf l.data = rspOf s.data := hr' .rsp (by decide)
    have hrec : recOf L l = recOf L s := recOf_of hth hsp hag
    -- RAX is `CURRENT`'s address, whose word the record's `+16`
    have hax : WordAt s.data.dmem (rspOf s.data + 16#64) 8 (reg s.data .rax).toNat :=
      hux .raxF16 (by rw [hu80]; simp)
    obtain ⟨a', ha', hcur, -⟩ := hlo.2.2.2.2.2.2
    have ea : BitVec.ofNat 64 a' = reg s.data .rax := by
      rw [show a' = (reg s.data .rax).toNat from ha'.2.symm.trans hax.2]; simp
    obtain ⟨i, -, hi, htb, -, htl, -⟩ := id hth
    have hwm : WordAt m (a + BitVec.ofNat 64 0) 8 (recOf L s + 16#64).toNat := by
      rw [BitVec.add_zero]
      have ea' : BitVec.ofNat 64 a' = a := ea
      refine wordAt_of_agree (fun j hj ↦ ?_) (ea' ▸ hcur)
      rw [← ea']; exact hsm.2 _ ⟨i, hi, htb, .inl (htl a' ha' _ (inRange_add _ hj (by omega)))⟩
    have e12 : reg l.data .r12 = recOf L l + 16#64 := by
      rw [show reg l.data .r12 = _ from hs.regs .r12 _ h12, hrec]
      show (Pool.envA { s.data with dmem := m } a 8).load 0 0 8 = _
      rw [DrainWalk.load_word (env := Pool.envA { s.data with dmem := m } a 8) (r := 0) (o := 0) hwm,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hokl := loopOk_of hlo hth (hr' .r14 (by decide)) (hr' .r15 (by decide)) (hr' .rbx (by decide))
      (hr' .rbp (by decide)) hsp hag
    have hcl : CntIn L 1 cntCap l := by have hc' := hc; rw [hK] at hc'; exact cntIn_of hc' hth hsp hag
    have hfr : FrR s := by rw [hK] at hpf; exact hpf
    have h13 := hr' .r13 (by decide)
    refine ev_landB hp hJ1 hb1 (by rw [hK']; rfl) (phOf_cases hpo) hpc' hux' hokl (by rw [hK']; exact hcl)
      (by rw [hK']; exact ⟨frR_of hfr hth h13 hsp hag, e12⟩) (by rw [hK', ← hpo, hK]; rfl)
      (by rw [hK', hrems, hK]; simp only [loopRem, h13]) hwks hoff

end

end ProverAsm.Threads.Inv
