module

public import ProverAsm.Whir.Open.Walk
public import ProverAsm.Runtime.X64.DispSite.Rt
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# An inlined dispatch in the body of a call that keeps `CallKept` (x86-64)

The body sets `IN_TASK` to `1`, runs the dispatch that the compiler inlined (a `SiteC`), and sets `IN_TASK` back to `0`. `CallKept` has `IN_TASK` at `0`, so it holds at the cut before the first store and after
the last one.

- `Lead`: a state after the cut, with writes to the body's own frame and to `IN_TASK` only.
- `BodyJob`: a job whose claims use bytes of the frame and of held blocks, and write held blocks only.
- `disp_step`: **the dispatch**, from the test of `POOL` to its end, with the cut's facts for the state where `IN_TASK` is `0` again.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- A byte of the body's frame, `F` bytes below the entry's RSP, below the pushed registers. -/
def FrLow (m0 : MachineData) (F : Nat) (q : BitVec 64) : Prop := (rspOf m0).toNat - F ≤ q.toNat ∧ q.toNat + 48 < (rspOf m0).toNat

/-- The dispatcher's `IN_TASK`. -/
abbrev itAt [Kraken.Labels] (tb : BitVec 64) : BitVec 64 := tb + addrOf inTaskDtpoffLabel

/-- **After the cut at `m1`**: the same frame, and no write but to the body's own bytes of it and to `IN_TASK`. -/
structure Lead [Kraken.Labels] (m0 : MachineData) (F : Nat) (tb : BitVec 64) (m1 s : MachineData) : Prop where
  rsp : rspOf s = rspOf m1
  df : s.df = false
  kept : Kept m1.dmem s.dmem
  same : SameOutside m1.dmem s.dmem fun q ↦ FrLow m0 F q ∨ q = itAt tb

/-- **`IN_TASK` is off the pool and the GOT slots**, and the read-only bytes of the site are in place. -/
structure SiteRo [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (vt : Label)
    (entry : Int64) : Prop where
  task : ¬ PoolReads pool wp T cell sc.tbs sc.off m0.dmem (itAt tb)
  taskGot : GotApart (itAt tb) 1
  taskRo : ¬ ThreadRo (itAt tb)
  ro : RoAt S σ T pool wp tb cell sc blocks ps m0 [(addrOf vt, vtableCall + 8)]
  slot : VtableSlotAt m0.dmem (addrOf vt) vtableCall entry
  gpc : NoWrap (addrOf globalPanicCountLabel) 8

/-- **A job of the body** at the site `C`, whose frame is at `Fr`, from the state `s`. `J`: the bytes that the claims use besides the GOT slots of the C library's memory functions; `Wr`: those that they write. -/
structure BodyJob [Host] (C : SiteC) (rt : Runtime) (T : Nat) (cell : BitVec 64) (m0 : MachineData) (F Sd : Nat) (own : List (BitVec 64 × Nat)) (job : Job) (J : BitVec 64 → Prop)
    (R W : Claim → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Inv : DataMem → Prop) (Wr : BitVec 64 → Prop) (s : MachineData) : Prop where
  data : job.data = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 C.env
  vtable : job.vtable = addrOf C.vt
  tasks : job.tasks = (C.tkVal s (rspOf m0 - BitVec.ofNat 64 F)).toNat
  small : job.tasks < 2 ^ 62
  bytes : ∀ q, J q → (FrLow m0 F q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q) ∨ InRegions own q
  reads : ∀ c q, R c q → J q ∨ CallGot q
  writes : ∀ c q, W c q → J q ∧ Wr q
  wr : ∀ q, Wr q → InRegions own q
  run : ClaimRunIn rt Sd T job cell Inv J eff W R fun _ ↦ False
  conf : Confined eff W R cell
  apart : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q
  inv : ∀ c d, (∀ q, (R c q ∧ J q) ∨ W c q → d.get? q = s.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d

/-- **What the dispatch leaves**, from the state `s` at the test of `POOL`: the cut's facts for each state that differs from this one in `IN_TASK` only, where it is `0`; the frame but for the words that the
publication writes; the bytes that no claim writes; and the claims' effects, one after the other. -/
structure Dispatched [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (own : List (BitVec 64 × Nat)) (F n : Nat) (C : SiteC) (job : Job) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Wr : BitVec 64 → Prop) (s e : MachineData) : Prop where
  rsp : rspOf e = rspOf m0 - BitVec.ofNat 64 F
  df : e.df = false
  kept : ∃ σ2 l2, ∀ e' : MachineData, rspOf e' = rspOf e → e'.df = false → Kept e.dmem e'.dmem → (∀ q, q ≠ itAt tb → e'.dmem.get? q = e.dmem.get? q) → e'.dmem.get? (itAt tb) = some 0 →
    CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ2 l2 own e'
  frame : FrSame m0 F (F + 8 + n) (C.frW.map fun x ↦ (x.1, x.1 + x.2)) s.dmem e.dmem
  held : ∀ q, InRegions own q → ¬ Wr q → e.dmem.get? q = s.dmem.get? q
  state : ∀ q, InRange ps proverStateBytes q → e.dmem.get? q = s.dmem.get? q
  run : ∃ cs d, Tiles T 0 job.tasks cs ∧ (∀ q, J q → d.get? q = s.dmem.get? q) ∧ ∀ q, J q → e.dmem.get? q = (runClaims eff cs d).get? q
  map : ∀ q, (s.dmem.get? q).isSome → ¬ RtMem σ T sc.lines m0.dmem q → ¬ InRegions blocks q → (e.dmem.get? q).isSome

/-- **What a dispatch leaves for a job that ends as `End` says**, as `Dispatched` but for its `run`: `End` holds between the memory `m'` at the call of `drain` and the memory `d` at its end, which have the job's bytes as at
the state `s` and as at the end `e`. `Hl`: the bytes that the dispatch itself changes; the job has none of them. -/
structure DispatchedTo [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (own : List (BitVec 64 × Nat)) (F n : Nat) (C : SiteC) (J : BitVec 64 → Prop) (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (Hl : MachineData → BitVec 64 → Prop) (Wr : BitVec 64 → Prop)
    (s e : MachineData) : Prop where
  rsp : rspOf e = rspOf m0 - BitVec.ofNat 64 F
  df : e.df = false
  kept : ∃ σ2 l2, ∀ e' : MachineData, rspOf e' = rspOf e → e'.df = false → Kept e.dmem e'.dmem → (∀ q, q ≠ itAt tb → e'.dmem.get? q = e.dmem.get? q) → e'.dmem.get? (itAt tb) = some 0 →
    CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ2 l2 own e'
  frame : FrSame m0 F (F + 8 + n) (C.frW.map fun x ↦ (x.1, x.1 + x.2)) s.dmem e.dmem
  held : ∀ q, InRegions own q → ¬ Wr q → e.dmem.get? q = s.dmem.get? q
  state : ∀ q, InRange ps proverStateBytes q → e.dmem.get? q = s.dmem.get? q
  run : ∃ (m' : MachineData) (d : DataMem) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat), End m' d σ1 l1 ∧ (∀ q, J q → m'.dmem.get? q = s.dmem.get? q) ∧ (∀ q, J q → ¬ Hl m' q) ∧
    ∀ q, J q → e.dmem.get? q = d.get? q
  map : ∀ q, (s.dmem.get? q).isSome → ¬ RtMem σ T sc.lines m0.dmem q → ¬ InRegions blocks q → (e.dmem.get? q).isSome

/-- **A block that the runtime gave** between `σ` and `σ2`, and that is no scratch line at the end (`l2`). -/
def NewAt (σ σ2 : RtState) (T : Nat) (lines l2 : Nat → BitVec 64 × Nat) (b : BitVec 64 × Nat) : Prop := b ∈ σ2.live ∧ (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) ∧ ∀ i < T, b ≠ lineBlock (l2 i)

end

public section

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 s : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n : Nat} {q : BitVec 64} {vt : Label} {entry : Int64}

theorem one_eq {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  have h : (q - a).toNat < 1 := h
  exact sub_eq_zero.mp (BitVec.eq_of_toNat_eq (by rw [show (q - a).toNat = 0 by omega]; rfl))

theorem gotApart_of (h : ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) : GotApart q 1 := fun l hl i hi hx ↦ h l hl i hi (one_eq hx).symm

theorem runClaims_out {eff : Claim → DataMem → DataMem} {W : Claim → BitVec 64 → Prop} (hc : ∀ c d p, ¬ W c p → (eff c d).get? p = d.get? p) (h : ∀ c, ¬ W c q) :
    ∀ (cs : List Claim) (d : DataMem), (runClaims eff cs d).get? q = d.get? q
  | [], _ => rfl
  | c :: cs, d => (runClaims_out hc h cs (eff c d)).trans (hc c d q (h c))

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1)
include H

/-- **`IN_TASK` is no byte of the pool.** -/
theorem SiteRo.off (R : SiteRo S σ T pool wp tb cell sc blocks ps m0 vt entry) : ¬ PoolByte σ T pool wp cell sc m0 (itAt tb) := by
  have h1 := H.task_shared fun hx ↦ R.task (.inl hx)
  rintro (hx | hx | hx)
  · exact h1 (.inl hx)
  · exact h1 (.inr hx)
  · exact R.task (.inr hx)

/-- A byte of the body's own frame is one that it may write. -/
theorem FrLow.mine (hq : FrLow m0 F q) (hF : F ≤ S) (hS : 48 ≤ S) : Mine S ps own m0 q := by
  have h1 := H.rsp
  unfold FrLow at hq
  exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes hS).mp hx; omega⟩

/-- The frame's words that the publication writes are the body's own. -/
theorem frW_low {C : SiteC} (hF : F ≤ S) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F) (hq : FrW C (rspOf m0 - BitVec.ofNat 64 F) q) : FrLow m0 F q := by
  obtain ⟨x, hx, hq⟩ := hq
  have h1 := H.rsp
  have h2 := H.sub hF
  have h3 := hfw x hx
  have h4 : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 x.1).toNat = (rspOf m0).toNat - F + x.1 := by rw [toNat_add_ofNat _ _ (by omega), h2]
  rw [inRange_iff (by rw [h4]; omega), h4] at hq
  unfold FrLow
  omega

include h

/-- **What the writes before the site touch**: no byte of the pool or its threads, none of the runtime's, no GOT slot. -/
theorem lead_off {F' : Nat} (R : SiteRo S σ T pool wp tb cell sc blocks ps m0 vt entry) (hF : F' ≤ S) (hS : 48 ≤ S) (hq : FrLow m0 F' q ∨ q = itAt tb) :
    ¬ PoolByte σ T pool wp cell sc m0 q ∧ ¬ RtMem σ' T lines' m1.dmem q ∧ GotApart q 1 := by
  rcases hq with hq | rfl
  · obtain ⟨h1, h2, h3, -⟩ := h.mine H hS (hq.mine (own := own) (ps := ps) H hF hS)
    exact ⟨h1, h2, gotApart_of h3⟩
  · exact ⟨R.off H, fun hx ↦ (h.back hx).elim H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_cons_of_mem _ hr, hin⟩, R.taskGot⟩

theorem got_ne (hg : GotApart q 1) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) (e : q = gotAddr l + BitVec.ofNat 64 i) : False :=
  hg l hl i hi (by rw [← e]; exact inRange_self (by decide))

/-- **The step of the runtime and the pool from the cut to the site**: none. -/
theorem lead_rt {F' : Nat} (R : SiteRo S σ T pool wp tb cell sc blocks ps m0 vt entry) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hS : 48 ≤ S) :
    DispatchRt rt σ' σ' pool wp cell T { sc with lines := lines' } [] lines' m1 s := by
  have hoff := fun q hq ↦ lead_off (q := q) H h R hF hS hq
  obtain ⟨freed, hf, hD, hK⟩ := h.run
  refine DispatchRt.of_agree (sc := { sc with lines := lines' }) ?_ h.ready ⟨rfl, rfl⟩ (fun q _ hm ↦ L.kept q hm) (fun q hq _ ↦ L.same q fun hx ↦ (hoff q hx).1 (h.pool_back (.inl hq))) rfl (fun q hq ↦ .inl hq)
    fun q hq ↦ L.same q fun hx ↦ (hoff q hx).1 (h.pool_back (.inr (.inl hq)))
  exact ProverX64V3Clmul.Runtime.RtAt.of_same hD.1 L.kept L.same (fun q hq ho ↦ (hoff q hq).2.1 (.inl ho)) fun l hl i hi hq ↦ got_ne H h (hoff _ hq).2.2 hl hi rfl

/-- What the pool has at the site is the pool's or its threads' at the entry. -/
theorem lead_pool {F' : Nat} (R : SiteRo S σ T pool wp tb cell sc blocks ps m0 vt entry) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hS : 48 ≤ S) (hq : PoolMem pool wp T s.dmem q) :
    PoolByte σ T pool wp cell sc m0 q := by
  rcases (lead_rt H h R L hF hS).2.2.2.1 q hq with hq | ⟨i, h0, hi, hx⟩
  · exact h.pool_back (.inl (.inl (.inl hq)))
  · exact h.pool_back (.inr (.inr ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩))

omit h in
/-- **The cut's memory with RSP 16 bytes below the entry's**: the call, as an entry of its own for the pool's contract. -/
theorem shifted (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1) (hS : 48 ≤ S) :
    ∃ mE : MachineData, mE.dmem = m1.dmem ∧ CallKept rt S σ T pool wp tb cell sc 16 blocks ps m0 σ' lines' own mE := by
  let mE : MachineData := { m1 with regs := m1.regs.set64 .rsp (rspOf m0 - BitVec.ofNat 64 16) }
  have hr : rspOf mE = rspOf m0 - BitVec.ofNat 64 16 := by
    show (m1.regs.set64 .rsp _).get64 .rsp = _
    rw [get64_set64_self]
  exact ⟨mE, rfl, h.walk H hS hr rfl (fun _ h ↦ h) (fun _ _ ↦ rfl) fun _ hq ↦ (hq : False).elim⟩

/-- **The site's point**, as the pool's lemmas take it. -/
theorem lead_pt {C : SiteC} (R : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt entry) (L : Lead m0 F tb m1 s) (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T)
    (hN : C.N + 8 ≤ F) (hkn : ∀ x ∈ C.kn, reg s x.1 = BitVec.ofNat 64 x.2) {mE : MachineData} (he : mE.dmem = m1.dmem) (hE : CallKept rt S σ T pool wp tb cell sc 16 blocks ps m0 σ' lines' own mE) :
    Pt C rt (S - 16) σ' T pool wp cell { sc with lines := lines' } mE (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' s := by
  have h1 := H.rsp
  have h2 := H.sub (n := F) (by omega)
  have h3 := H.sub (n := 16) (by omega)
  have hal := H.align
  have hS48 : 48 ≤ S := by omega
  have hoff := fun q hq ↦ lead_off (q := q) (F' := F) H h R (by omega) hS48 hq
  have D := lead_rt H h R L (by omega) hS48
  have hready : PoolReady σ' T pool wp cell { sc with lines := lines' } s.dmem := D.2.2.1
  have W := (hready.1.2.1 hT).words
  have same : ∀ {q}, PoolByte σ T pool wp cell sc m0 q → s.dmem.get? q = mE.dmem.get? q := fun hq ↦ he ▸ L.same _ fun hx ↦ (hoff _ hx).1 hq
  have pm : ∀ {q}, PoolMem pool wp T m1.dmem q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ h.pool_back (.inl (.inl (.inl hq)))
  have nil : RoAt S σ T pool wp tb cell sc blocks ps m0 [] := R.ro.sub fun _ h ↦ (nomatch h)
  have lnil : Lent S (S - 16) ps own m0 mE [] := fun _ h ↦ (nomatch h)
  have vt : ∀ {q}, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → InRegions [(addrOf C.vt, vtableCall + 8)] q := fun hq ↦
    ⟨_, List.mem_singleton_self _, BarFix.sub (N := vtableCall + 8) hq (Nat.le_refl _) (by decide)⟩
  have hvt := fun {q} (hq : InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q) ↦ R.ro.now H hE (vt hq)
  have retE : ∀ {q}, scratchRet mE (S - 16) q → scratchRet m0 S q := fun hq ↦ stk_ret H (hE.callee_ret H (by omega) (by omega) hq)
  refine
    { two := hT
      entry := ⟨rt, hE.rtPre H (by omega) (by omega), hE.ready, lnil.sharedApart H hE hS48 (by omega) (by omega) nil, fun q hq ↦ hE.scr_stack H (by omega) (by omega) hq,
        fun _ ⟨_, hr, _⟩ ↦ (nomatch hr), fun _ _ _ ⟨_, hr, _⟩ ↦ (nomatch hr), fun q hq ↦ ?_⟩
      top := by rw [h2]; omega
      low := by rw [h2]; omega
      align := by rw [h2]; omega
      stk := fun q a b ↦ ?_
      since := .write (fun q hq ↦ L.kept q (he ▸ hq)) ((hready.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1) (fun q hq ↦ same (pm ⟨hT, ?_⟩)) fun q hq ↦ same (h.pool_back (.inr (.inl ?_)))
      live := fun _ hb _ _ ↦ hb
      rt := D.1
      tls := hready.1.2.2.2.1
      idle := ⟨W.1, W.2.1, W.2.2.1, W.2.2.2.2.2, W.2.2.2.1, W.2.2.2.2.1⟩
      ro := fun q hq ↦ ?_
      vt := fun q hq ↦ (hvt hq).2.2.2.2.1
      gpc := R.gpc
      kn := hkn }
  · obtain ⟨-, b1, b2, b3, -, b5⟩ := hvt hq
    exact ⟨b1, b2, fun hx ↦ b5 (retE hx), by rwa [List.append_nil]⟩
  · unfold scratchRet
    have e : (rspOf mE - BitVec.ofNat 64 (S - 16)).toNat = (rspOf m0).toNat - S := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hE.rsp, h3]; omega), hE.rsp, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h2] at a b
    rw [inRange_iff (by rw [e]; omega), e]
    omega
  · exact hq.elim (fun hq ↦ .inl (BarFix.sub hq (by decide) (by decide))) fun hq ↦ .inr (.inl hq)
  · obtain ⟨i, h0, hi, hx⟩ := hq
    exact ⟨i, h0, hi, by rwa [(hready.1.2.2.2.1 i hi).2.2.2.2.1] at hx⟩
  · have reads : DispatchReads pool wp T cell m1.dmem q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ h.pool_back (.inl (.inl hq))
    rcases hq with hq | hq | hq | hq
    · exact same (reads (.inr (hq.imp_right (Or.imp_right .inl))))
    · refine he ▸ L.same _ fun hx ↦ ?_
      rcases hx with hx | rfl
      · unfold FrLow at hx
        exact (H.threadRo hT q hq).1 (H.stkR.mpr (by omega))
      · exact R.taskRo hq
    · refine he ▸ L.same _ fun hx ↦ ?_
      rcases hx with hx | rfl
      · unfold FrLow at hx
        exact (hvt hq).2.2.2.2.2 (H.stkR.mpr (by omega))
      · exact (R.ro.free _ (vt hq)).2.2.2 rfl
    · exact same (reads (.inr (.inr (.inr (.inr hq)))))

end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n k : Nat} {C : SiteC} {s : MachineData} {st : MachineState} {job : Job} {J : BitVec 64 → Prop}
  {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {Inv : DataMem → Prop} {Wr : BitVec 64 → Prop}
  (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1)
include H h

/-- **The bytes of a job of the body**: those of the frame, of held blocks and of the read-only data `ts` are bytes that a job may use. -/
theorem lead_byte {F' : Nat} {mE : MachineData} (L : Lead m0 F' tb m1 s) (hF48 : 48 ≤ F) (hS : Sd + drainFrame + 8 + F ≤ S) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F) {ts : List (BitVec 64 × Nat)} (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts)
    (bytes : ∀ q, J q → (FrLow m0 F q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q) ∨ InRegions own q ∨ InRegions ts q)
    (hE : CallKept rt S σ T pool wp tb cell sc 16 blocks ps m0 σ' lines' own mE) (q : BitVec 64) (hq : J q) :
    JobByte C σ' T pool wp cell { sc with lines := lines' } mE (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' s q := by
  have h1 := H.rsp
  have h2 := H.sub (n := F) (by omega)
  have hS48 : 48 ≤ S := by omega
  have back : ∀ {q}, PoolBytes σ' T pool wp cell sc.tbs mE.dmem q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ (hE.shared_back hq).imp_right .inl
  obtain ⟨b1, b2, b3, b4, b5⟩ : ¬ PoolByte σ T pool wp cell sc m0 q ∧ ¬ RtMem σ' T lines' m1.dmem q ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ ((rspOf m0).toNat - F - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F) ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q := by
    rcases bytes q hq with hy | ⟨b, hb, hy⟩ | hy
    · obtain ⟨b1, b2, b3, -⟩ := h.mine H hS48 (hy.1.mine (own := own) (ps := ps) H (by omega) hS48)
      exact ⟨b1, b2, b3, fun hx ↦ by have := hy.1; unfold FrLow at this; omega, hy.2⟩
    · obtain ⟨b1, b2, b3, -⟩ := h.mine H hS48 (.inr (.inr ⟨b, hb, hy⟩))
      refine ⟨b1, b2, b3, fun hx ↦ h.own_stk H hb hy (H.stkR.mpr (by omega)), fun hx ↦ ?_⟩
      have := frW_low H (by omega) hfw hx
      unfold FrLow at this
      exact h.own_stk H hb hy (H.stkR.mpr (by omega))
    · obtain ⟨-, a2, a3, a4, a5, a6⟩ := hro.now H h hy
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun l hl i hi hx ↦ ?_, fun hx ↦ a6 (H.stkR.mpr (by omega)), fun hx ↦ ?_⟩
      · obtain ⟨-, c2, c3, -⟩ := hro.free q hy
        rcases hx with hx | hx | ⟨i, hi, hx⟩
        · exact c3 (.inl hx)
        · exact c3 (.inr hx)
        · obtain ⟨r, hr, hz⟩ := cell_region hi hx
          exact c2 ⟨r, List.mem_append_left _ hr, hz⟩
      · rcases hx with hx | hx | ⟨i, hi, hx⟩
        · exact a3 hx
        · exact not_none_of_some a2 hx
        · obtain ⟨r, hr, hz⟩ := line_region (sc := { sc with lines := lines' }) hi hx
          exact a4 ⟨r, hr, hz⟩
      · obtain ⟨r, hr, hz⟩ := hy
        exact (hro.off r hr).2 l hl i hi (hx ▸ hz)
      · have := frW_low H (by omega) hfw hx
        unfold FrLow at this
        exact a6 (H.stkR.mpr (by omega))
  have hmap : (m1.dmem.get? q).isSome := by
    cases hg : m1.dmem.get? q with
    | some _ => rfl
    | none => exact absurd (.inr (.inl (by rw [hg]; rfl))) b2
  exact ⟨L.kept q hmap, fun hx ↦ b1 (back hx), ⟨fun hx ↦ b2 (.inl hx), gotApart_of b3, fun i hi hx ↦ hx.elim (fun hx ↦ b1 (.inr (.inr ⟨i, hi, hx⟩))) fun hx ↦ b2 (.inr (.inr ⟨i, hi, hx⟩))⟩,
    by rw [h2]; exact b4, b5⟩

/-- **The bytes of a job at the site**: those of the frame, of held blocks and of the read-only data `ts` are bytes that a job may use, and a claim may write those of the held blocks. -/
theorem lead_bytes {entry : Int64} (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt entry) (L : Lead m0 F tb m1 s) (hF48 : 48 ≤ F) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T)
    (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F) {ts : List (BitVec 64 × Nat)} (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts)
    (bytes : ∀ q, J q → (FrLow m0 F q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q) ∨ InRegions own q ∨ InRegions ts q) (wr : ∀ q, Wr q → InRegions own q)
    {mE : MachineData} (hE : CallKept rt S σ T pool wp tb cell sc 16 blocks ps m0 σ' lines' own mE) :
    VtableSlotAt mE.dmem (addrOf C.vt) vtableCall entry ∧ (∀ q, J q → JobByte C σ' T pool wp cell { sc with lines := lines' } mE (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' s q) ∧
      ∀ q, Wr q → ¬ scratchRet mE (S - 16) q ∧ ¬ PoolBytes σ' T pool wp cell sc.tbs mE.dmem q ∧ ¬ ReadOnly cell C.vt q := by
  have h1 := H.rsp
  have h2 := H.sub (n := F) (by omega)
  have hS48 : 48 ≤ S := by omega
  have retE : ∀ {q}, scratchRet mE (S - 16) q → scratchRet m0 S q := fun hq ↦ stk_ret H (hE.callee_ret H (by omega) (by omega) hq)
  have vt : ∀ {q}, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → InRegions [(addrOf C.vt, vtableCall + 8)] q := fun hq ↦
    ⟨_, List.mem_singleton_self _, BarFix.sub (N := vtableCall + 8) hq (Nat.le_refl _) (by decide)⟩
  have back : ∀ {q}, PoolBytes σ' T pool wp cell sc.tbs mE.dmem q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ (hE.shared_back hq).imp_right .inl
  refine ⟨⟨Ro.ro.word H hE (List.mem_singleton_self _) (Nat.le_refl _) Ro.slot.1, Ro.slot.2⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · exact lead_byte H h L hF48 hS hfw hro bytes hE q hq
  · obtain ⟨b, hb, hy⟩ := wr q hq
    have hp := h.own_pool H hb hy
    refine ⟨fun hx ↦ h.own_stk H hb hy (retE hx), fun hx ↦ hp (back hx), fun hx ↦ ?_⟩
    have reads : DispatchReads pool wp T cell m1.dmem q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ h.pool_back (.inl (.inl hq))
    have src := h.own_src hb hy
    rcases hx with hx | hx | hx | hx
    · exact hp (reads (.inr (hx.imp_right (Or.imp_right .inl))))
    · obtain ⟨-, a1, -, a2⟩ := H.threadRo hT q hx
      have a3 := (H.start hT).1 q (.inr hx)
      rcases src with (hz | hz | ⟨i, hi, hz⟩) | ⟨r, hr, hz⟩
      · exact a1 hz
      · exact not_none_of_some a3 hz
      · obtain ⟨r, hr, hz⟩ := line_region hi hz
        exact a2 ⟨r, List.mem_append_left _ hr, hz⟩
      · exact a2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hz⟩
    · obtain ⟨a1, a2, -, -⟩ := Ro.ro.free q (vt hx)
      obtain ⟨a3, a4, -⟩ := Ro.ro.now H h (vt hx)
      rcases src with (hz | hz | ⟨i, hi, hz⟩) | ⟨r, hr, hz⟩
      · exact a1 hz
      · rw [← a3] at hz
        exact not_none_of_some a4 hz
      · obtain ⟨r, hr, hz⟩ := line_region hi hz
        exact a2 ⟨r, List.mem_append_left _ hr, hz⟩
      · exact a2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hz⟩
    · exact hp (reads (.inr (.inr (.inr (.inr hx)))))

/-- **The job is one of the site.** -/
theorem lead_job (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (L : Lead m0 F tb m1 s) (hF48 : 48 ≤ F) (hS : Sd + drainFrame + 8 + F ≤ S)
    (hT : 2 ≤ T) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F) (hd : DrainSpecMachine rt Sd cell sc.off) (B : BodyJob C rt T cell m0 F Sd own job J R W eff Inv Wr s)
    {mE : MachineData} (hE : CallKept rt S σ T pool wp tb cell sc 16 blocks ps m0 σ' lines' own mE) :
    JobAt C rt (S - 16) σ' T pool wp cell { sc with lines := lines' } mE (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' job J R W eff Wr (fun _ ↦ False) s := by
  obtain ⟨g1, g2, g3⟩ := lead_bytes (ts := []) H h Ro L hF48 hS hT hfw (Ro.ro.sub fun _ h ↦ (nomatch h)) (fun q hq ↦ (B.bytes q hq).imp_right .inl) B.wr hE
  refine
    { data := B.data
      vtable := B.vtable
      entry := g1
      tasks := B.tasks
      small := B.small
      byte := g2
      reads := fun c q _ hq ↦ B.reads c q hq
      writes := fun c q _ hq ↦ B.writes c q hq
      wr := g3
      run := fun {o m slot out J₀ I} hA hm hmap hJ ↦ ?_
      loc := fun {m m' σ1 l1} D hm q h3 h4 ↦ ?_ }
  · exact ClaimRunIn.dispatch hd hA B.run B.conf B.apart hJ fun c d _ hag hmj ↦ B.inv c d (fun q hq ↦ hq.elim (fun hq ↦ (hag q (.inl hq.1)).trans (hm q hq.2)) fun hq ↦ (hag q (.inr hq)).trans (hm q (B.writes c q hq).1)) hmj
  · obtain ⟨cs, -, hs⟩ := D.run
    rw [hs q fun hx ↦ h3 (hx.imp_right (Or.imp_right (Or.imp_right And.left)))]
    exact runClaims_out B.conf.1 (fun c hw ↦ h4 (B.writes c q hw).2) cs _

omit h in
/-- What is not mapped at the site was not mapped at the cut, so the runtime's memory there is the cut's, and no byte of the pool. -/
theorem lead_src {F' : Nat} {e0 : Nat → BitVec 64 × Nat} (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' e0 own m1) (L : Lead m0 F' tb m1 s) :
    (∀ {q}, (s.dmem.get? q).isNone → (m1.dmem.get? q).isNone) ∧ (∀ {q}, RtMem σ' T e0 s.dmem q → RtMem σ' T e0 m1.dmem q) ∧ ∀ {q}, RtMem σ' T e0 s.dmem q → ¬ PoolByte σ T pool wp cell sc m0 q := by
  have noneL : ∀ {q}, (s.dmem.get? q).isNone → (m1.dmem.get? q).isNone := fun {q} hn ↦ by
    cases hg : m1.dmem.get? q with
    | none => rfl
    | some _ => exact absurd (L.kept q (by rw [hg]; rfl)) (by cases hg' : s.dmem.get? q <;> simp_all)
  have rtL : ∀ {q}, RtMem σ' T e0 s.dmem q → RtMem σ' T e0 m1.dmem q := fun hx ↦ hx.imp_right (Or.imp_left noneL)
  have src : ∀ {q}, RtMem σ' T e0 s.dmem q → ¬ PoolByte σ T pool wp cell sc m0 q := fun hx hq ↦
    (h.back (rtL hx)).elim (H.poolByte hq).2.1 fun ⟨r, hr, hin⟩ ↦ (H.poolByte hq).2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
  exact ⟨noneL, rtL, src⟩

/-- **The step of the runtime and the pool from the site on**, from what the site's end says of them. -/
theorem site_rt {F' : Nat} {vt : Label} {entry : Int64} {e : MachineData} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 vt entry) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hS48 : 48 ≤ S)
    (step : RtStep rt T sc.tbs sc.off σ' lines' σ2 l2 s e) (idle : 2 ≤ T → PoolIdle pool wp T e.dmem)
    (statics : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → e.dmem.get? q = s.dmem.get? q) (woken : 2 ≤ T → Woken T wp σ'.thr s.dmem e.dmem)
    (ids : WorkerIdsSet T wp sc.tbs s.dmem → WorkerIdsSet T wp sc.tbs e.dmem) (arr0 : 2 ≤ T → ∀ q, InRange wp workerBytes q → e.dmem.get? q = s.dmem.get? q) :
    DispatchRt rt σ' σ2 pool wp cell T { sc with lines := lines' } [] l2 s e := by
  have D1 := lead_rt H h Ro L hF hS48
  have hready : PoolReady σ' T pool wp cell { sc with lines := lines' } s.dmem := D1.2.2.1
  obtain ⟨-, -, src⟩ := lead_src H h L
  refine rt_of (st := ⟨e, 0⟩) (sc := { sc with lines := lines' }) step idle statics woken ids arr0 hready (fun i hi q hq hx ↦ ?_) fun i h0 hi j hj he ↦ ?_
  · exact src (.inr (.inr ⟨i, hi, hq⟩)) (lead_pool H h Ro L hF hS48 hx)
  · have hq : InRange (σ'.thr i) threadBytes (σ'.thr i) := inRange_self (by decide)
    refine src (q := σ'.thr i) (.inr (.inr ⟨j, hj, ?_⟩)) (h.pool_back (.inr (.inr ⟨(by omega), .inl (.inl ⟨i, h0, hi, .inl hq⟩)⟩)))
    rw [← show (σ'.thr i, threadBytes) = lineBlock (lines' j) from he]
    exact hq

/-- **The cut after the site**, which holds the blocks `own'`: those of the cut before it, and blocks that the runtime gave since. -/
theorem kept_new {F' : Nat} {e e' : MachineData} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {own' : List (BitVec 64 × Nat)} {entry : Int64}
    (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt entry) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hFF : F ≤ F') (hF48 : 48 ≤ F) (hS : Sd + drainFrame + 8 + F ≤ S)
    (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F) (wr : ∀ q, Wr q → InRegions own q) (D2 : DispatchRt rt σ' σ2 pool wp cell T { sc with lines := lines' } [] l2 s e) (rsp : rspOf e = rspOf m0 - BitVec.ofNat 64 F)
    (kept : ∀ q, ¬ RtMem σ' T lines' s.dmem q → (s.dmem.get? q).isSome → (e.dmem.get? q).isSome)
    (off : ∀ q, ¬ DispatchMem (Sd + drainFrame + 8) σ' pool wp T { sc with lines := lines' } m1 q → ¬ Wr q → ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q → e.dmem.get? q = s.dmem.get? q)
    (how : ∀ b ∈ own', b ∈ own ∨ b ∈ σ2.live ∧ (∀ q, InRange b.1 b.2 q → RtMem σ' T lines' m1.dmem q) ∧ b ∉ ({ sc with lines := l2 } : Scratches).blocks T) (hn : own'.Nodup)
    (r1 : rspOf e' = rspOf e) (r2 : e'.df = false) (r3 : Kept e.dmem e'.dmem) (r4 : ∀ q, q ≠ itAt tb → e'.dmem.get? q = e.dmem.get? q) (r5 : e'.dmem.get? (itAt tb) = some 0) :
    CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ2 l2 own' e' := by
  have h1 := H.rsp
  have h2 := H.sub (n := F) (by omega)
  have hS48 : 48 ≤ S := by omega
  have D1 := lead_rt H h Ro L hF hS48
  obtain ⟨noneL, rtL, src⟩ := lead_src H h L
  have D3 : DispatchRt rt σ' σ2 pool wp cell T { sc with lines := lines' } [] l2 m1 e' := by
    have D := (DispatchRt.trans (sc := { sc with lines := lines' }) D1 D2 (fun q _ hm ↦ L.kept q hm) (h.run.elim fun _ x ↦ x.2.1.1) h.ready fun _ h ↦ (nomatch h))
    refine DispatchRt.keep (f := []) (W := fun q ↦ q = itAt tb) D r3 (fun q hq ↦ r4 q hq) (fun q hq ↦ ?_) (fun l hl i hi hq ↦ Ro.taskGot l hl i hi (by rw [hq]; exact inRange_self (by decide)))
      fun q hq hx ↦ ?_
    · subst hq
      have t := lead_off (F' := F) H h Ro (by omega) hS48 (q := itAt tb) (.inr rfl)
      refine ⟨fun ho ↦ ?_, fun hx ↦ ?_⟩
      · rcases D2.2.2.2.2.2.2.1 _ ho with hx | hx | ⟨r, hr, hx⟩
        · exact t.2.1 (.inl hx)
        · exact t.2.1 (.inr (.inl (noneL hx)))
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          exact t.2.1 (.inr (.inr ⟨i, List.mem_range.mp hi, hx⟩))
      · rcases hx with (hx | hx) | hx
        · rcases D2.2.2.2.1 _ hx with hx | ⟨i, h0, hi, hx⟩
          · exact t.1 (lead_pool H h Ro L (by omega) hS48 hx)
          · exact t.1 (h.pool_back (.inr (.inr ⟨(by omega), .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩)))
        · exact Ro.task (.inl (.inr hx))
        · exact Ro.task (.inr hx)
    · obtain ⟨i, h0, hi, hq⟩ := hq
      rw [hx] at hq
      exact Ro.off H (.inr (.inl (.inl ⟨i, hi, .inr hq⟩)))
  refine h.dispatch (f' := F) (own' := own') (old := []) (W := fun q ↦ FrLow m0 F' q ∨ Wr q) H hF48 hS D3 (fun q a hm ↦ ?_) (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (r1.trans rsp) r2
    (fun b hb ↦ (how b hb).imp (⟨·, List.not_mem_nil⟩) fun ⟨x1, x2, x3⟩ ↦ ⟨x1, fun q hq ↦ .inl (x2 q hq), x3⟩) hn
  · exact r3 q (kept q (fun hx ↦ a (.inl (rtL hx))) (L.kept q hm))
  · by_cases hi : q = itAt tb
    · subst hi
      have t := h.inTask.byte (i := 0) (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at t
      rw [r5, t]
      rfl
    · rw [r4 q hi, off q (fun hx ↦ hq (.inl hx)) (fun hx ↦ hq (.inr (.inr hx))) fun hx ↦ hq (.inr (.inl (by have := frW_low H (by omega) hfw hx; unfold FrLow at this ⊢; omega)))]
      exact L.same q fun hx ↦ hx.elim (fun hx ↦ hq (.inr (.inl hx))) hi
  · exact hq.elim (fun hx ↦ hx.mine H hF hS48) fun hx ↦ .inr (.inr (wr q hx))

/-- **What a job leaves**, from the bytes that its run may write. `F'`: how much of the stack the code before the run may have written. -/
theorem left_of {F' : Nat} {e : MachineData} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {Hl : MachineData → BitVec 64 → Prop} {entry : Int64}
    (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt entry) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hFF : F ≤ F') (hF48 : 48 ≤ F) (hS : Sd + drainFrame + 8 + F ≤ S)
    (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F) (wr : ∀ q, Wr q → InRegions own q) (D2 : DispatchRt rt σ' σ2 pool wp cell T { sc with lines := lines' } [] l2 s e) (rsp : rspOf e = rspOf m0 - BitVec.ofNat 64 F) (df : e.df = false)
    (kept : ∀ q, ¬ RtMem σ' T lines' s.dmem q → (s.dmem.get? q).isSome → (e.dmem.get? q).isSome)
    (off : ∀ q, ¬ DispatchMem (Sd + drainFrame + 8) σ' pool wp T { sc with lines := lines' } m1 q → ¬ Wr q → ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q → e.dmem.get? q = s.dmem.get? q)
    (run : ∃ (m' : MachineData) (d : DataMem) (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat), End m' d σ1 l1 ∧ (∀ q, J q → m'.dmem.get? q = s.dmem.get? q) ∧ (∀ q, J q → ¬ Hl m' q) ∧ ∀ q, J q → e.dmem.get? q = d.get? q) :
    DispatchedTo rt S σ T pool wp tb cell sc blocks ps m0 own F n C J End Hl Wr s e := by
  have h1 := H.rsp
  have h2 := H.sub (n := F) (by omega)
  have hS48 : 48 ≤ S := by omega
  have hdr : drainFrame = 128 := rfl
  have D1 := lead_rt H h Ro L hF hS48
  obtain ⟨noneL, rtL, src⟩ := lead_src H h L
  have hlow : ∀ q, scratch m1 (Sd + drainFrame + 8) q ↔ (rspOf m0).toNat - F - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F := fun q ↦ by
    have e : (rspOf m1 - BitVec.ofNat 64 (Sd + drainFrame + 8)).toNat = (rspOf m0).toNat - F - (Sd + drainFrame + 8) := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h.rsp, h2]; omega), h.rsp, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold scratch
    rw [inRange_iff (by rw [e]; omega), e]
    omega
  have wrOwn : ∀ {q}, Wr q → ∃ b ∈ own, InRange b.1 b.2 q := fun hq ↦ wr _ hq
  have notFr : ∀ {q}, ¬ scratchRet m0 S q → ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q := fun hq hx ↦ by
    have := frW_low H (by omega) hfw hx
    unfold FrLow at this
    exact hq (H.stkR.mpr (by omega))
  refine ⟨rsp, df, ⟨σ2, l2, fun e' r1 r2 r3 r4 r5 ↦ ?_⟩, fun o ho hr ↦ ?_, fun q ⟨b, hb, hq⟩ hw ↦ ?_, fun q hq ↦ ?_, run, fun q hm a1 a2 ↦ ?_⟩
  · exact kept_new H h Ro L hF hFF hF48 hS hfw wr D2 rsp kept off (fun b hb ↦ .inl hb) (own_nodup h) r1 r2 r3 r4 r5
  · have hst := slot_cases H hAr (F := F) (by omega) ho
    have hn := H.slot_nat hAr.wrap (F := F) (by omega) ho
    refine off _ (h.still_keep_disp hst.1 fun hx ↦ ?_) (fun hx ↦ ?_) fun ⟨x, hx, hin⟩ ↦ ?_
    · have := (hlow _).mp hx
      omega
    · obtain ⟨b, hb, hin⟩ := wrOwn hx
      exact (h.own_src hb hin).elim hst.1.1 fun ⟨r, hr, hin⟩ ↦ hst.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    · have h3 := hfw x hx
      have h4 : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 x.1).toNat = (rspOf m0).toNat - F + x.1 := by rw [toNat_add_ofNat _ _ (by omega), h2]
      rw [inRange_iff (by rw [h4]; omega), h4, hn] at hin
      have := hr (x.1, x.1 + x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      simp only at this
      omega
  · exact off q (h.own_keep_disp H hS hb hq) hw (notFr (h.own_stk H hb hq))
  · obtain ⟨b1, b2, -, -⟩ := h.mine H hS48 (.inr (.inl hq))
    have hst : ¬ scratchRet m0 S q := fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, hq⟩
    refine off q (fun hx ↦ ?_) (fun hx ↦ ?_) (notFr hst)
    · rcases h.disp_back hx with hx | hx | hx
      · have := (hlow _).mp hx
        exact hst (H.stkR.mpr (by omega))
      · exact b2 hx
      · exact b1 (h.disp_pool hx)
    · obtain ⟨b, hb, hin⟩ := wrOwn hx
      exact h.own_ps H hb hin hq
  · exact kept q (fun hx ↦ (h.back (rtL hx)).elim a1 a2) hm


/-- **The dispatch of a job that ends as `End` says, or stops**, from the test of `POOL`: as `disp_to`, with the cut's facts also for blocks that the runtime gave since (`NewAt`). -/
theorem disp_ends (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hC : C.Ok) (hp : Placed C.code k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (L : Lead m0 F tb m1 st.data)
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T) (hN : C.N + 8 ≤ F) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hbud : rt.budget ≤ Sd + drainFrame)
    (wr : ∀ q, Wr q → InRegions own q) {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {stop : MachineState → Prop} (hst : StopsOk stop)
    (hJ : ∀ mE, CallKept rt S σ T pool wp tb cell sc 16 blocks ps m0 σ' lines' own mE →
      JobTo C rt (S - 16) σ' T pool wp cell { sc with lines := lines' } mE (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' job J R W End Wr stop st.data) (hpc : st.pc = Host.addrOf (k + C.start)) :
    Eventually (step1 Host.exe) (fun e ↦ stop e ∨ e.pc = Host.addrOf (k + C.fin) ∧ (∀ p ∈ C.regs, reg e.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      DispatchedTo rt S σ T pool wp tb cell sc blocks ps m0 own F n C J End (Hole Sd T σ' lines' (LateFree σ' wp T sc.tbs)) Wr st.data e.data ∧
      ∃ (m' : MachineData) (d : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat), End m' d σ2 l2 ∧ (∀ q, J q → e.data.dmem.get? q = d.get? q) ∧ SameOutside d e.data.dmem (InRange pool poolBytes) ∧
        ∀ own' : List (BitVec 64 × Nat), (∀ b ∈ own', b ∈ own ∨ NewAt σ' σ2 T lines' l2 b) → own'.Nodup → ∀ e' : MachineData, rspOf e' = rspOf e.data → e'.df = false → Kept e.data.dmem e'.dmem →
          (∀ q, q ≠ itAt tb → e'.dmem.get? q = e.data.dmem.get? q) → e'.dmem.get? (itAt tb) = some 0 → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ2 l2 own' e') st := by
  have h1 := H.rsp
  have h2 := H.sub (n := F) (by omega)
  have hS48 : 48 ≤ S := by omega
  have hdr : drainFrame = 128 := rfl
  obtain ⟨mE, he, hE⟩ := shifted H h hS48
  have P := lead_pt (Sd := Sd) H h Ro L hF48 h16 hS hT hN hkn he hE
  have hrsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 F := L.rsp.trans h.rsp
  refine (site_to hC hp P hpc hrsp L.df hbud hst (hJ mE hE)).mono fun e hx ↦ ?_
  refine hx.imp_right fun ⟨σ2, l2, E⟩ ↦ ?_
  have D1 := lead_rt H h Ro L (by omega) hS48
  have hready : PoolReady σ' T pool wp cell { sc with lines := lines' } st.data.dmem := D1.2.2.1
  have hanw := (hready.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, rtL, -⟩ := lead_src H h L
  have D2 := site_rt H h Ro L (by omega) hS48 E.step (fun _ ↦ E.idle) E.statics (fun _ ↦ E.woken) E.ids fun _ ↦ E.arr0
  have hlow : ∀ q, scratch m1 (Sd + drainFrame + 8) q ↔ (rspOf m0).toNat - F - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F := fun q ↦ by
    have e : (rspOf m1 - BitVec.ofNat 64 (Sd + drainFrame + 8)).toNat = (rspOf m0).toNat - F - (Sd + drainFrame + 8) := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h.rsp, h2]; omega), h.rsp, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold scratch
    rw [inRange_iff (by rw [e]; omega), e]
    omega
  obtain ⟨m, d, D, d1, d2, d3, -, d5⟩ := E.ends
  have off : ∀ q, ¬ DispatchMem (Sd + drainFrame + 8) σ' pool wp T { sc with lines := lines' } m1 q → ¬ Wr q → ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q → e.data.dmem.get? q = st.data.dmem.get? q := fun q a1 a2 a3 ↦ by
    refine E.off q (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ ?_) (fun hx ↦ ?_) a2 a3
    · exact a1 (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩)))))
    · refine a1 (.inr (.inr (.inr (.inl ?_))))
      rcases hx with hx | ⟨i, -, hi, hx⟩
      · exact .inr ⟨hT, hx⟩
      · refine .inl ⟨hT, .inr (.inl ?_)⟩
        have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
        unfold NoWrap workerBytes at hanw
        unfold InRange workerBytes at hx ⊢
        unfold workerBytes at h1
        bv_omega
    · rw [h2] at hx
      exact a1 (.inl ((hlow q).mpr (by omega)))
    · rcases rtL hx with hx | hx | ⟨i, hi, hx⟩
      · exact a1 (.inr (.inl hx))
      · exact a1 (.inr (.inr (.inl hx)))
      · exact a1 (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
  refine ⟨E.pc, E.regs, left_of H h hAr Ro L (by omega) (Nat.le_refl _) hF48 hS hfw wr D2 E.rsp E.df E.kept off ⟨m, d, σ2, l2, D, d1, d2, d3⟩, m, d, σ2, l2, D, d3, d5,
    fun own' ho hn e' r1 r2 r3 r4 r5 ↦ kept_new H h Ro L (by omega) (Nat.le_refl _) hF48 hS hfw wr D2 E.rsp E.kept off (fun b hb ↦ (ho b hb).imp_right fun ⟨n1, n2, n3⟩ ↦ ⟨n1, fun q hq ↦ ?_, fun hx ↦ ?_⟩) hn r1 r2 r3 r4 r5⟩
  · rcases Classical.em (b ∈ σ'.live) with hl | hl
    · obtain ⟨i, hi, rfl⟩ := n2.resolve_left fun hx ↦ hx hl
      exact .inr (.inr ⟨i, hi, hq⟩)
    · exact rtL (E.step.2.2.2.2.2.1 b n1 hl q hq)
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
    exact n3 i (List.mem_range.mp hi) he.symm

/-- **The dispatch of a job that ends as `End` says**, from the test of `POOL` to its end. -/
theorem disp_to (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hC : C.Ok) (hp : Placed C.code k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (L : Lead m0 F tb m1 st.data)
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T) (hN : C.N + 8 ≤ F) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hbud : rt.budget ≤ Sd + drainFrame)
    (wr : ∀ q, Wr q → InRegions own q) {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (hJ : ∀ mE, CallKept rt S σ T pool wp tb cell sc 16 blocks ps m0 σ' lines' own mE →
      JobTo C rt (S - 16) σ' T pool wp cell { sc with lines := lines' } mE (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' job J R W End Wr (fun _ ↦ False) st.data) (hpc : st.pc = Host.addrOf (k + C.start)) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + C.fin) ∧ (∀ p ∈ C.regs, reg e.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      DispatchedTo rt S σ T pool wp tb cell sc blocks ps m0 own F n C J End (Hole Sd T σ' lines' (LateFree σ' wp T sc.tbs)) Wr st.data e.data) st :=
  (disp_ends H h hAr hC hp Ro L hF48 h16 hS hT hN hfw hkn hbud wr ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩ hJ hpc).mono fun _ hx ↦ have ⟨a, b, D, _⟩ := hx.resolve_left id; ⟨a, b, D⟩

/-- **The dispatch of a job of effects**, from the test of `POOL` to its end. -/
theorem disp_step (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hC : C.Ok) (hp : Placed C.code k) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (L : Lead m0 F tb m1 st.data)
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hT : 2 ≤ T) (hN : C.N + 8 ≤ F) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hkn : ∀ x ∈ C.kn, reg st.data x.1 = BitVec.ofNat 64 x.2) (hbud : rt.budget ≤ Sd + drainFrame) (hd : DrainSpecMachine rt Sd cell sc.off)
    (B : BodyJob C rt T cell m0 F Sd own job J R W eff Inv Wr st.data) (hpc : st.pc = Host.addrOf (k + C.start)) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = Host.addrOf (k + C.fin) ∧ (∀ p ∈ C.regs, reg e.data p.1 = p.2.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 F) p.1) ∧
      Dispatched rt S σ T pool wp tb cell sc blocks ps m0 own F n C job J eff Wr st.data e.data) st := by
  refine (disp_to (job := job) (J := J) (R := R) (W := W) (End := fun m d σ1 l1 ↦ DrainEnd Sd T job 0 eff (LateFree σ' wp T sc.tbs) rt σ' sc.tbs sc.off lines' m { m with dmem := d } σ1 l1) H h hAr hC hp Ro L hF48 h16 hS hT hN hfw hkn hbud B.wr (fun mE hE ↦ ?_)
    hpc).mono fun e ⟨a, b, D⟩ ↦ ⟨a, b, D.rsp, D.df, D.kept, D.frame, D.held, D.state, ?_, D.map⟩
  · have Jb := lead_job H h Ro L hF48 hS hT hfw hd B hE
    exact { Jb with run := fun {_ m _ _ _ _} hD h1 h2 h3 ↦ (Jb.run hD h1 h2 h3).mono fun st hx ↦ hx.imp_right fun ⟨a, b, c, ⟨σ1, l1, h⟩, w⟩ ↦
      ⟨a, b, c, ⟨σ1, l1, h.step, h.hole, h.saved.2, Jb.loc (m' := { m with dmem := st.data.dmem }) h h1, h⟩, w, h.ids wp hD.there.array.1⟩ }
  · obtain ⟨m', d, σ1, l1, D', d1, d2, d3⟩ := D.run
    obtain ⟨cs, ht, hs⟩ := D'.run
    exact ⟨cs, m'.dmem, ht, d1, fun q hq ↦ (d3 q hq).trans (hs q fun hx ↦ d2 q hq (hx.imp_right (Or.imp_right (Or.imp_right And.left))))⟩

#guard_axioms disp_ends
#guard_axioms disp_to
#guard_axioms disp_step

end

end

end ProverAsm.Whir.Open
