module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundState
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Goes
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Grow
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundWalks

/-!
# The position rounds of `prove_layer`: a round's head (x86-64)

`head_pad`: from 8373 to 8389: the tables padded to an even length. An odd length pushes a zero entry, for which the buffer grows.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll learnOk)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits AllocAbort)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (inRange_of_lt eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (layerCode)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry localPad)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code)
open LeanVM.Parameters LeanVM.Protocol.Compile

open ProverAsm.Bus.X64.Sort (ev_add ev_eq)

set_option Elab.async false

@[expose] public section

/-- `RawVec<[F192; 4]>::grow_one`. -/
abbrev growSym : Label := ProverAsm.Runtime.X64.GrowOneCopies.f192x4GrowOneSym

/-- The tables' length and its room, at a round's head. -/
def QHead (v : RV) (g : Nat → BitVec 64) : Prop := g 61 = BitVec.ofNat 64 v.t.size ∧ g 39 = BitVec.ofNat 64 v.t.size

/-- The tables' length. -/
def QLen (v : RV) (g : Nat → BitVec 64) : Prop := g 61 = BitVec.ofNat 64 v.t.size

/-- The state with padded tables. -/
def padV (v : RV) : RV := { v with t := localPad v.t }

end

public section

theorem call_grow : (8379, some growSym) ∈ callsIn layerCode 0 layerCode.length ∧ growSym ∉ stopEntries ∧ '@' ∉ growSym.toList := by decide +kernel

theorem words_8373 : (⟨0, 1264, 8, .var 39⟩ : Write) ∈ c8373.words ∧ (⟨0, 1272, 8, .var 54⟩ : Write) ∈ c8373.words := by decide +kernel

theorem words_8380 : (⟨0, 1264, 8, .var 39⟩ : Write) ∈ c8380L.words ∧ (⟨0, 1272, 8, .var 54⟩ : Write) ∈ c8380L.words := by decide +kernel

theorem regs_8373 : w8373.S1.reg .rsp = some (.ptr 0 8) ∧ w8373.S1.reg .rdi = some (.ptr 0 1264) := by decide +kernel

theorem zeros_8380 : (List.range 12).all (fun i ↦ ProverX64V3Clmul.Runtime.wroteAt 1 (8 * i) 8 (.lit 0) w8380.S0.mem) = true := by decide +kernel

/-- An entry of twelve zero words. -/
theorem zero_entry {d : DataMem} {p : BitVec 64} (h : ∀ i < 12, WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 0) : EntryAt d p zeroEntry := by
  have e : ∀ j < 4, ElemAt d (p + BitVec.ofNat 64 (24 * j)) (0 : E) := fun j hj ↦ elemAt_iff.mpr fun k hk i hi ↦ by
    have := known_of (w := 0#64) (h (3 * j + k) (by omega)) hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    rw [show 24 * j + (8 * k + i) = 8 * (3 * j + k) + i by omega, this]
    congr 2
    interval_cases k <;> rfl
  have e0 := e 0 (by decide)
  rw [show p + BitVec.ofNat 64 (24 * 0) = p from BitVec.add_zero p] at e0
  exact ⟨e0, e 1 (by decide), e 2 (by decide), e 3 (by decide)⟩

variable [Host] {k S : Nat} {c : LCall} {E : RK} {v : RV} {s0 st : MachineState}

/-- The tables' block is none of the others. -/
theorem RS.tabNot {x : Rx} {g : Nat → BitVec 64} {d : MachineData} (hR : RS c E v x g d) : tabB g ∉ (g 41, 264) :: E.K := fun hin ↦ by
  have h' := hR.run.blApart
  rw [hR.bl] at h'
  have := (List.pairwise_cons.mp h').1 _ hin
  have h'' := (hR.run.blocks _ hR.tabMem).2.1
  unfold Apart at this
  omega

/-- **What `grow_one` leaves.** -/
@[expose] def Grown (c : LCall) (E : RK) (x : Rx) (g : Nat → BitVec 64) (st1 st2 : MachineState) (σ2 : RtState) (h' : VecHdr) : Prop :=
  st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧
      LRun c x.lines ((h'.ptr, 96 * h'.cap.toNat) :: (g 41, 264) :: E.K) x.sp x.pf x.pv σ2 st2.data ∧
      LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (InRegions [tabB g]) fun _ ↦ False) [(0, 16), (1264, 1264 + 16)] st1.data σ2 st2.data ∧
      ProverAsm.Statement.RawVec.RawVecAt st2.data.dmem (c.l + BitVec.ofNat 64 1264) h' ∧ h'.cap.toNat = max (2 * (g 39).toNat) 4 ∧
      BytesAt st2.data.dmem h'.ptr (bytesOf st1.data.dmem (g 54) (96 * (g 39).toNat))

/-- **The buffer grows.** -/
theorem grow_call (he : LEntry c) (hg : GrowOneAbortFor growSym 96 8 c.rt S) (hSi : S ≤ 32760) (h1 : 0 < v.t.size) (h2 : v.t.size ≤ 1600) {x : Rx} {g : Nat → BitVec 64} {st1 : MachineState}
    (hA : TAt k c c8373 (fun g d ↦ RS c E v x g d ∧ QHead v g) g st) (hm : Match (c8373.envAt k g st.data) w8373.S1 st1.data) (hpc : st1.pc = Kraken.label! growSym) :
    Goes k s0 (fun st2 ↦ ∃ σ2 h', Grown c E x g st1 st2 σ2 h') st1 := by
  obtain ⟨hP, hq1, hq2⟩ := hA.p
  obtain ⟨hR, hS⟩ := hP.leaf he hA hm (lim := l8373) (by decide) (by decide) (by decide +kernel)
  have hrsp := hA.rsp8 (by decide) hm regs_8373.1
  have hdi : reg st1.data .rdi = c.l + BitVec.ofNat 64 1264 := by
    refine (hm.regs .rdi _ regs_8373.2).trans ?_
    show (c8373.envAt k g st.data).base 0 + 1264#64 = _
    rw [show (c8373.envAt k g st.data).base 0 = c.l from Env.base_eq (reg0 hA.fixed (by decide))]
  have hcap : (g 39).toNat = v.t.size := by rw [hq2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hraw : ProverAsm.Statement.RawVec.RawVecAt st1.data.dmem (c.l + BitVec.ofNat 64 1264) ⟨g 39, g 54⟩ := by
    refine ⟨hA.word (by decide) hS words_8373.1 (by decide) (by decide), ?_⟩
    have := hA.word (by decide) hS words_8373.2 (by decide) (by decide)
    rw [BitVec.add_assoc]
    exact this
  have hbl := hR.bl
  have hnd := hR.tabNot
  refine Goes.cpsStop (Stp := AllocAbort) (P := fun st2 ↦ ∃ σ2 h', st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧
      LRun c x.lines ((h'.ptr, 96 * h'.cap.toNat) :: (g 41, 264) :: E.K) x.sp x.pf x.pv σ2 st2.data ∧
      LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (InRegions [tabB g]) fun _ ↦ False) [(0, 16), (1264, 1264 + 16)] st1.data σ2 st2.data ∧
      ProverAsm.Statement.RawVec.RawVecAt st2.data.dmem (c.l + BitVec.ofNat 64 1264) h' ∧ h'.cap.toNat = max (2 * (g 39).toNat) 4 ∧
      BytesAt st2.data.dmem h'.ptr (bytesOf st1.data.dmem (g 54) (96 * (g 39).toNat)))
    (fun R hab cont ↦ LRun.grow (h0 := ⟨g 39, g 54⟩) (keep := (g 41, 264) :: E.K) hg hSi he hR.run hrsp hR.df hpc hdi (by decide) (by decide) hraw
      (fun e ↦ by have e : g 39 = 0 := e; rw [e] at hcap; change 0 = _ at hcap; omega) hR.tabMem (by rw [hbl]; exact List.sublist_cons_self ..) hnd
      (by show 96 * (g 39).toNat < _; omega) (by unfold GrowFits; show 96 * max (2 * (g 39).toNat) 4 + 8 ≤ _; omega) hab
      fun st2 σ2 h' a1 a2 a3 a4 a5 a6 a7 ↦ cont st2 ⟨σ2, h', a1, a2, a3, a4, a5, a6, a7⟩)
    (fun s hs hr1 hr2 ↦ refused_sub call_grow.1 call_grow.2 hr1 hpc hs hr2) fun st2 h ↦ .done h

/-- The buffer's words get their ghosts. -/
theorem grow_learn (he : LEntry c) {x : Rx} {g : Nat → BitVec 64} {st1 st2 : MachineState} {σ2 : RtState} {h' : VecHdr} {P : (Nat → BitVec 64) → MachineData → Prop} (hA : TAt k c c8373 P g st)
    (hm : Match (c8373.envAt k g st.data) w8373.S1 st1.data) (hret : retOf st1.data = Host.addrOf (k + 8380)) (h : Grown c E x g st1 st2 σ2 h') :
    ∃ g3, TAt k c c8380L (fun _ _ ↦ True) g3 st2 ∧ (∀ j < 130, j ≠ 39 → j ≠ 54 → g3 j = g j) ∧ g3 39 = h'.cap ∧ g3 54 = h'.ptr := by
  obtain ⟨hpc2, hsv, -, hL, hraw2, -, -⟩ := h
  have hrsp := hA.rsp8 (by decide) hm regs_8373.1
  have h2 := hA.back he hm hL (dx := []) (P' := fun g' _ ↦ g' = g) (B := c8380) (σ := []) (res := []) (fun r b n hr hb ↦ by
    rw [Cut.regions_get, show c8373.rs[r]? = none from List.getElem?_eq_none hr] at hb
    cases hb) hsv (hpc2.trans hret) (by rw [hL.rsp, hrsp, BitVec.add_assoc]; rfl) b8380 (gC_nil ..)
  rw [gC_nil] at h2
  obtain ⟨g3, hA3, hg3⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) [(0, 1264, 39), (0, 1272, 54)] (h2.facts (P' := fun _ _ ↦ True) trivial) k8380W.1 fun _ _ ↦ trivial
  have hl3 : ∀ j < 130, j ≠ 39 → j ≠ 54 → g3 j = g j := fun j _ h39 h54 ↦ hg3 j fun w hw e ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h39 e
    · exact h54 e
  have hA3 : TAt k c c8380L (fun _ _ ↦ True) g3 st2 := hA3
  have v39 : g3 39 = h'.cap := hA3.ghost (by decide) words_8380.1 hraw2.1
  have v54 : g3 54 = h'.ptr := hA3.ghost (by decide) words_8380.2 (by have := hraw2.2; rw [BitVec.add_assoc] at this; exact this)
  exact ⟨g3, hA3.facts trivial, hl3, v39, v54⟩

/-- **The state with the grown buffer.** -/
theorem grow_rs (he : LEntry c) {x : Rx} {g g3 : Nat → BitVec 64} {st1 st2 : MachineState} {σ2 : RtState} {h' : VecHdr} (hR : RS c E v x g st1.data) (hcap : (g 39).toNat = v.t.size) (h1 : 0 < v.t.size)
    (h2 : v.t.size ≤ 1600) (h : Grown c E x g st1 st2 σ2 h') (hl3 : ∀ j < 130, j ≠ 39 → j ≠ 54 → g3 j = g j) (v39 : g3 39 = h'.cap) (v54 : g3 54 = h'.ptr) :
    ∃ x2, RS c E v x2 g3 st2.data ∧ v.t.size + 1 ≤ (g3 39).toNat := by
  obtain ⟨-, -, hR2, hL, -, hcap2, hby⟩ := h
  have hbl := hR.bl
  have hnd := hR.tabNot
  have n39 : (g3 39).toNat = 2 * v.t.size ∨ (g3 39).toNat = 4 := by rw [v39, hcap2, hcap]; omega
  have n39' : 2 * v.t.size ≤ (g3 39).toNat ∧ (g3 39).toNat ≤ 3200 := by rw [v39, hcap2, hcap]; omega
  let x2 : Rx := { x with bl := (h'.ptr, 96 * h'.cap.toNat) :: (g 41, 264) :: E.K, σ := σ2 }
  have gk : ∀ j, stab j → g3 j = g j := fun j hj ↦ by
    have := stab_lt (.inl hj)
    refine hl3 j this.1 ?_ ?_ <;> unfold stab at hj <;> omega
  -- The state at the new buffer.
  have same2 : ∀ b ∈ (g 41, 264) :: E.K, ∀ q, InRange b.1 b.2 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun b hb q hq ↦ by
    have hb' : b ∈ x.bl := by rw [hbl]; exact List.mem_cons_of_mem _ hb
    refine (hL.keep q ⟨hR.run.keepB he hb' hq, fun ⟨b2, h2, hq2⟩ ↦ ?_, id⟩).1
    rw [List.mem_singleton.mp h2] at hq2
    exact hR.run.apart hb' hR.tabMem (fun e ↦ hnd (e ▸ hb)) hq hq2
  have hR3 : RS c E v x2 g3 st2.data := by
    refine ⟨hR2, hL.df, saved_keep he hR.run hR.saved hL fun q hq ↦ ?_, hR.sp, hR.pf, fun j hj ↦ (gk j hj).trans (hR.low j hj), (hl3 58 (by decide) (by decide) (by decide)).trans hR.rnd, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨b2, h2, hq2⟩ := hq.resolve_right id
      rw [List.mem_singleton.mp h2] at hq2
      exact (hR.run.block_off he hR.tabMem hq2).1
    · show (h'.ptr, 96 * h'.cap.toNat) :: (g 41, 264) :: E.K = _
      unfold tabB
      rw [v39, v54, gk 41 (by unfold stab; decide)]
    · rw [v54]
      intro i hi
      have hlen : (bytesOf st1.data.dmem (g 54) (96 * (g 39).toNat)).length = 96 * (g 39).toNat := by simp [NativeRustcX64.bytesOf]
      refine (hR.tab i hi).congrTo fun j hj ↦ ?_
      have hi' : 96 * i + j < 96 * (g 39).toNat := by omega
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, hby _ (by rw [hlen]; exact hi')]
      have hmap := (hR.run.frame.2.2.1.2.2 _ (hR.run.blocks _ hR.tabMem).1).1 _ hi'
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hmap
      have hy : st1.data.dmem.get? (g 54 + BitVec.ofNat 64 (96 * i + j)) = some y := hy
      refine (congrArg some ?_).trans hy.symm
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hy, Option.getD_some]
    · rw [hl3 42 (by decide) (by decide) (by decide)]; exact hR.num
    · rw [gk 41 (by unfold stab; decide)]
      refine fun i hi ↦ ElemAt.congr (hR.chal i hi) fun j hj ↦ same2 _ (List.mem_cons_self ..) _ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_of_lt _ (show 24 * i + j < 264 from by have := hR.num.2; omega)
    · exact fun b hb q hq ↦ (same2 b (List.mem_cons_of_mem _ hb) q hq).trans (hR.kept b hb q hq)
  exact ⟨x2, hR3, by omega⟩

/-- **The new entry's place.** -/
theorem push_place (he : LEntry c) {x : Rx} {g3 : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop} (hA3 : TAt k c c8380L P g3 st) (hR3 : RS c E v x g3 st.data)
    (g61 : g3 61 = BitVec.ofNat 64 v.t.size) (hroom : v.t.size + 1 ≤ (g3 39).toNat) :
    ∃ g4, TAt k c c8380W (fun _ _ ↦ True) g4 st ∧ (∀ j, j < 130 → j ≠ 71 → g4 j = g3 j) ∧ g4 71 = g3 54 + BitVec.ofNat 64 (96 * v.t.size) := by
  let E3 := c8380L.envAt k g3 st.data
  have v71 : gOf σ8380W E3 71 = g3 54 + BitVec.ofNat 64 (96 * v.t.size) := by
    have h61 : (Sym.var 61).eval E3 = BitVec.ofNat 64 v.t.size := g61
    refine (ev_add ..).trans (congrArg (g3 54 + ·) ((nv_shl (nv_add h61 (nv_mul h61 2)) (by decide)).trans (congrArg _ (by omega))))
  have vlow : ∀ j < 130, gOf σ8380W E3 j = if j = 71 then gOf σ8380W E3 71 else g3 j := fun j hj ↦ by
    split
    · rename_i e; rw [e]
    · rename_i e
      exact gOf_ne fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact e
  have hw := hR3.run.blk he hR3.tabMem (o := 96 * v.t.size) (n := 96) (by decide) (show 96 * v.t.size + 96 ≤ 96 * (g3 39).toNat by omega)
  have hf4 : Fixed (blank c) 74472 (gOf σ8380W E3) := hA3.fixed.of_low fun j hj ↦ by rw [vlow j (by omega), ite_eq_right (by omega)]
  have hr4 : RegsAt c st.data c8380W (gOf σ8380W E3) := by
    refine RegsAt.of (rs := [(71, 96)]) (wr := [(71, 96)]) rfl (by decide) (by decide) (fun e he' ↦ ?_) fun e he' e' hee hne ↦ ?_
    · rw [List.mem_singleton] at he'
      subst he'
      show Reg1 c.dc st.data (gOf σ8380W E3 71, 96)
      rw [v71]; exact hw.1
    · rw [List.mem_singleton] at he' hee
      exact absurd (he'.trans hee.symm) hne
  have hA4 : TAt k c c8380W (fun g' _ ↦ g' = gOf σ8380W E3) (gOf σ8380W E3) st :=
    hA3.edge (B := c8380W) he hA3.m hA3.pc k8380W.2 (hr4.fresh he hf4 (by decide)) (fun q hq ↦ by
      have hq : q ∈ [_] := hq
      rw [List.mem_singleton] at hq
      subst hq
      exact (BitVec.add_zero _).symm) (fun q hq ↦ absurd hq List.not_mem_nil) rfl
  generalize hg4 : gOf σ8380W E3 = g4 at hA4 v71 vlow hr4
  have low4 : ∀ j, j < 130 → j ≠ 71 → g4 j = g3 j := fun j hj h ↦ by rw [vlow j hj, ite_eq_right h]
  exact ⟨g4, hA4.facts trivial, low4, v71⟩

/-- **The state with the new entry.** -/
theorem push_rs (he : LEntry c) {x : Rx} {g3 g4 : Nat → BitVec 64} {st5 : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop} (hA4 : TAt k c c8380W P g4 st) (hR3 : RS c E v x g3 st.data)
    (hroom : v.t.size + 1 ≤ (g3 39).toNat) (hodd : v.t.size % 2 = 1) (low4 : ∀ j, j < 130 → j ≠ 71 → g4 j = g3 j) (v71 : g4 71 = g3 54 + BitVec.ofNat 64 (96 * v.t.size))
    (hm5 : Match (c8380W.envAt k g4 st.data) w8380.S0 st5.data) : RS c E (padV v) x g4 st5.data ∧ (padV v).t.size = v.t.size + 1 := by
  have hR4 : RS c E v x g4 st.data := hR3.ghost fun j hj ↦ low4 j (stab_lt hj).1 (by have := stab_lt hj; omega)
  have hb1 : (c8380W.regions g4)[1]? = some (g3 54 + BitVec.ofNat 64 (96 * v.t.size), 96) := by
    rw [Cut.regions_get]
    show some (g4 71, 96) = _
    rw [v71]
  have hw := hR3.run.blk he hR3.tabMem (o := 96 * v.t.size) (n := 96) (by decide) (show 96 * v.t.size + 96 ≤ 96 * (g3 39).toNat by omega)
  -- The entry is pushed.
  have hlt63 : 96 * v.t.size < 2 ^ 63 ∧ (g3 39).toNat ≤ 4000 := by have := hR3.cap; omega
  have hw5 : writesWithin w8380.S0 l8380 = true := by decide +kernel
  have hold : tabB g4 = tabB g3 := by unfold tabB; rw [low4 39 (by decide) (by decide), low4 54 (by decide) (by decide)]
  have hin : ∀ q, InLim (c8380W.envAt k g4 st.data) l8380 q → InRange c.l 74480 q ∨ InRange (g3 54 + BitVec.ofNat 64 (96 * v.t.size)) 96 q := fun q ⟨w, hw, b, sz, hb, q1, q2⟩ ↦ by
    have hb : (c8380W.regions g4)[w.1]? = some (b, sz) := hb
    simp only [l8380, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [reg0 hA4.fixed (by decide)] at hb
      cases hb
      refine .inl ?_
      unfold InRange; bv_omega
    · rw [hb1] at hb
      cases hb
      refine .inr ?_
      unfold InRange; bv_omega
  obtain ⟨hR5, hS5, -, hdf5⟩ := hA4.leaf he hR4.run hm5 (by decide) (lim := l8380) (by decide) hw5 fun q ⟨w, hw', b, sz, hb, q1, q2⟩ ↦ by
    have hb : (c8380W.regions g4)[w.1]? = some (b, sz) := hb
    rw [show l8380.filter (·.1 != 0) = [(1, 0, 96)] by decide, List.mem_singleton] at hw'
    subst hw'
    rw [hb1] at hb
    cases hb
    exact .inr ⟨_, hR3.tabMem, hw.2 q (show InRange (g3 54 + BitVec.ofNat 64 (96 * v.t.size)) 96 q by unfold InRange; bv_omega)⟩
  have hS5' := hS5.mono hin
  have same5 : ∀ b ∈ (g3 41, 264) :: E.K, ∀ q, InRange b.1 b.2 q → st5.data.dmem.get? q = st.data.dmem.get? q := fun b hb q hq ↦ hS5' q fun hf ↦ by
    have hb' : b ∈ x.bl := by rw [hR3.bl]; exact List.mem_cons_of_mem _ hb
    exact hf.elim (fun hf ↦ (hR3.run.block_off he hb' hq).1 (frame_ret he hf)) fun hf ↦ hR3.run.apart hb' hR3.tabMem (fun e ↦ hR3.tabNot (e ▸ hb)) hq (hw.2 q hf)
  have hpad : (padV v).t = v.t.push zeroEntry := by unfold padV localPad; rw [ite_eq_left hodd]
  have hsz : (padV v).t.size = v.t.size + 1 := by rw [hpad, Array.size_push]
  refine ⟨?_, hsz⟩
  have s41 : g4 41 = g3 41 := low4 41 (by decide) (by decide)
  refine ⟨hR5, hdf5.trans hR4.df, hR4.run.saved he hR4.saved (D := InRange (g3 54 + BitVec.ofNat 64 (96 * v.t.size)) 96) hS5' fun q hq ↦ .inr ⟨_, hR3.tabMem, hw.2 q hq⟩, hR4.sp, hR4.pf, hR4.low, hR4.rnd,
    ?_, hR4.bl, ?_, hR4.num, ?_, fun b hb q hq ↦ (same5 b (List.mem_cons_of_mem _ hb) q hq).trans (hR4.kept b hb q hq)⟩
  · rw [hsz, low4 39 (by decide) (by decide)]; omega
  · rw [low4 54 (by decide) (by decide)]
    intro i hi
    rw [hsz] at hi
    by_cases hlt : i < v.t.size
    · rw [hpad, show (v.t.push zeroEntry).getD i zeroEntry = v.t.getD i zeroEntry by simp [Array.getElem?_push_lt, hlt, Array.getD_eq_getD_getElem?]]
      refine (hR3.tab i hlt).congr fun j hj ↦ hS5' _ fun hf ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hf
      have hin' : InRange (tabB g3).1 (tabB g3).2 (g3 54 + BitVec.ofNat 64 (96 * i + j)) := inRange_of_lt _ (show 96 * i + j < 96 * (g3 39).toNat by omega)
      refine hf.elim (fun hf ↦ (hR3.run.block_off he hR3.tabMem hin').1 (frame_ret he hf)) fun hf ↦ ?_
      have hnw : (g3 54).toNat + 96 * (g3 39).toNat ≤ 2 ^ 64 := (hR3.run.frame.2.2.1.2.2 _ (hR3.run.blocks _ hR3.tabMem).1).2.1
      unfold InRange at hf
      have e1 : (g3 54 + BitVec.ofNat 64 (96 * i + j)).toNat = (g3 54).toNat + (96 * i + j) := toNat_add_ofNat _ _ (by omega)
      have e2 : (g3 54 + BitVec.ofNat 64 (96 * v.t.size)).toNat = (g3 54).toNat + 96 * v.t.size := toNat_add_ofNat _ _ (by omega)
      rw [BitVec.toNat_sub, e1, e2] at hf
      omega
    · obtain rfl : i = v.t.size := by omega
      rw [hpad, show (v.t.push zeroEntry).getD v.t.size zeroEntry = zeroEntry by simp [Array.getD_eq_getD_getElem?]]
      exact zero_entry fun i hi ↦ TAt.wrote hm5 hb1 (by omega) (List.all_eq_true.mp zeros_8380 i (List.mem_range.mpr hi))
  · rw [s41]
    refine fun i hi ↦ ElemAt.congr ((s41 ▸ hR4.chal) i hi) fun j hj ↦ same5 _ (List.mem_cons_self ..) _ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (show 24 * i + j < 264 from by have h1 := hR4.num.2; have : i < v.cs.length := hi; omega)

/-- **A zero entry is pushed.** -/
theorem push (hp : Placed code k) (he : LEntry c) (hodd : v.t.size % 2 = 1) (hA : RAt k c E v c8380L (fun g ↦ g 61 = BitVec.ofNat 64 v.t.size ∧ v.t.size + 1 ≤ (g 39).toNat) st) :
    Goes k s0 (RAt k c E (padV v) c8389 (QLen (padV v))) st := by
  obtain ⟨x, g3, hA3⟩ := hA
  obtain ⟨hR3, g61, hroom⟩ := hA3.p
  obtain ⟨g4, hA4, low4, v71⟩ := push_place he hA3 hR3 g61 hroom
  refine Goes.of (hA4.walk hp w8380 ⟨trivial, trivial⟩ ⟨fun st5 ⟨hm5, _, hpc5⟩ ↦ .done _ ?_, trivial⟩)
  obtain ⟨hR5, hsz⟩ := push_rs he hA4 hR3 hroom hodd low4 v71 hm5
  have hl5 : ∀ j < 130, j ≠ 61 → gOf σ8389 (c8380W.envAt k g4 st.data) j = g4 j := fun j _ h ↦ gOf_ne fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact h
  refine ⟨x, _, hA4.edge (B := c8389) he hm5 hpc5 k8389' (fresh2_none (Nat.le_refl _)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    ⟨hR5.ghost fun j hj ↦ hl5 j (stab_lt hj).1 (by have := stab_lt hj; omega), ?_⟩⟩
  show (g4 61 + 1#64) = _
  rw [low4 61 (by decide) (by decide), g61, hsz, BitVec.ofNat_add]

/-- **The tables padded to an even length.** -/
theorem head_pad (hp : Placed code k) (he : LEntry c) (hg : GrowOneAbortFor growSym 96 8 c.rt S) (hSi : S ≤ 32760) (h1 : 0 < v.t.size) (h2 : v.t.size ≤ 1600)
    (hA : RAt k c E v c8373 (QHead v) st) : Goes k s0 (RAt k c E (padV v) c8389 (QLen (padV v))) st := by
  obtain ⟨x, g, hA⟩ := hA
  obtain ⟨hP, hq1, hq2⟩ := hA.p
  have hpar : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 61) (.lit 1)) (.lit 0)).eval (c8373.envAt k g st.data) = decide (v.t.size &&& 1 = 0) :=
    nv_eq8 (nv_and (show g 61 = _ from hq1) (by decide) (by decide)) (nv_lit 0) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
  rw [Nat.and_one_is_mod] at hpar
  refine Goes.bind (N := fun st1 ↦ RAt k c E (padV v) c8389 (QLen (padV v)) st1 ∨ v.t.size % 2 = 1 ∧ Match (c8373.envAt k g st.data) w8373.S1 st1.data ∧
      st1.pc = Kraken.label! growSym ∧ retOf st1.data = Host.addrOf (k + 8380)) (Goes.of (hA.walk hp w8373 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩)) ?_
  · have h0 := of_decide_eq_true (hpar.symm.trans hc.1)
    have hpad : padV v = v := by unfold padV localPad; rw [ite_eq_right (by omega)]
    rw [hpad]
    obtain ⟨hR, -⟩ := hP.leaf he hA hm (lim := l8373) (by decide) (by decide) (by decide +kernel)
    exact .done _ (.inl ⟨x, _, hA.edge (B := c8389) he hm hpc k8389 (fresh2_none (Nat.le_refl _)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨hR, hq1⟩⟩)
  · have h0 := of_decide_eq_false (hpar.symm.trans hc.1)
    exact .done _ (.inr ⟨by omega, hm, hpc⟩)
  rintro st1 (h | ⟨hodd, hm, hpc, hret⟩)
  · exact .done h
  have hrun := (hP.leaf he hA hm (lim := l8373) (by decide) (by decide) (by decide +kernel)).1
  have hcap : (g 39).toNat = v.t.size := by rw [hq2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine (grow_call he hg hSi h1 h2 hA hm hpc).bind fun st2 ⟨σ2, h', h⟩ ↦ ?_
  obtain ⟨g3, hA3, hl3, v39, v54⟩ := grow_learn he hA hm hret h
  obtain ⟨x2, hR3, hroom⟩ := grow_rs he hrun hcap h1 h2 h hl3 v39 v54
  exact push hp he hodd ⟨x2, g3, hA3.facts ⟨hR3, (hl3 61 (by decide) (by decide) (by decide)).trans hq1, hroom⟩⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round.head_pad
