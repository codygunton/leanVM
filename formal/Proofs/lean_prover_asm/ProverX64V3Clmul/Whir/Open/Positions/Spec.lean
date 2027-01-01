module

public import ProverX64V3Clmul.Whir.Open.Positions.Loop
import all ProverX64V3Clmul.Whir.Open.Positions.Checks
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
public import ProverX64V3Clmul.Whir.Ends
import ProverAsm.Heavy

/-!
# `CutTree::group_positions` meets its contract

- `s0`: the entry to the return of `groups`, whose contract is a hypothesis.
- `positions_named`: a run returns with the leaves of the groups, or its `malloc` was refused, or an allocation inside `groups` or inside the list's growth was. `positions_spec`: the same without
  the calls' names.
-/

namespace ProverX64V3Clmul.Whir.Open.Positions

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Commit.CutTreeGroupPositions (code entryLabel)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Model.Merkle (CutTree)

set_option Elab.async false

@[expose] public section

/-- **The calls of `group_positions` that may end at a refused allocation**, its code at `k`. -/
def positionsStage [Host] (k : Nat) : Stage :=
  { allocStage k [("malloc", 88)] with subs := [ProverX64V3Clmul.Commit.CutTreeGroups.entryLabel, pcsReserveSym].map growSub }

/-- The call at `m`. -/
def fx [Kraken.Labels] (rt : Runtime) (σ : RtState) (m : MachineData) (S n : Nat) : Fx := Fx.of rt σ m S 128 ["malloc", "free"] [(reg m .rdx, 8 * n)] [(reg m .rdi, 24)]

end

public section

/-! ## The groups -/

theorem dedup_length : ∀ l : List Nat, (ProverAsm.Model.Merkle.dedupAdjacent l).length ≤ l.length
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _
  | a :: b :: l => by
    have ih := dedup_length (b :: l)
    unfold ProverAsm.Model.Merkle.dedupAdjacent
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem groups_length (t : CutTree) (qs : List Nat) : (t.groups qs).length ≤ qs.length := by
  refine (dedup_length _).trans ?_
  rw [List.length_mergeSort, List.length_map]

theorem groups_ne (t : CutTree) {qs : List Nat} (h : qs ≠ []) : 0 < (t.groups qs).length := by
  obtain ⟨q, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact List.length_pos_of_mem ((CutTree.mem_groups t _ _).mpr ⟨q, List.mem_cons_self, rfl⟩)

/-- No end of a group wraps. -/
theorem groups_end (t : CutTree) {qs : List Nat} (h : ∀ q ∈ qs, q < 2 ^ 63) (hc : t.cut < 63) {g : Nat} (hg : g ∈ t.groups qs) : (g + 1) * 2 ^ t.cut < 2 ^ 64 := by
  obtain ⟨q, hq, rfl⟩ := (CutTree.mem_groups t _ _).mp hg
  have h1 := h q hq
  have h2 : 2 ^ t.cut < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) hc
  have h3 := Nat.div_mul_le_self q (2 ^ t.cut)
  rw [Nat.shiftRight_eq_div_pow, mul_split]
  omega

theorem positions_eq (t : CutTree) (qs : List Nat) : t.groupPositions qs = (List.range ((t.groups qs).length * 2 ^ t.cut)).map fun i ↦ (t.groups qs).getD (i / 2 ^ t.cut) 0 * 2 ^ t.cut + i % 2 ^ t.cut := by
  rw [← leaves_eq _ _ (Nat.two_pow_pos _), CutTree.groupPositions]
  congr 1
  funext g
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_split, Nat.add_sub_cancel_left]

section
variable [Host] {x : Fx} {k : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the entry to the return of `groups`.** -/
theorem s0 (hp : Placed code k) (hx : Ok x) (hF : x.F = 128) {t : CutTree} {qs : List Nat} {q r : BitVec 64} (hne : qs ≠ []) (hn : qs.length < 2 ^ 62) (hc : t.cut < 64) {Sg : Nat}
    (hgr : GroupsSpec x.rt Sg) (hS : Sg + 128 ≤ x.S) (hgot : In x.Rd (gotAddr "malloc") 8) (hgot' : In x.Rd (gotAddr "free") 8) (hQ : UsizesAt x.m0.dmem q qs)
    (hqR : In x.Rd q (8 * qs.length)) (hqG : GotApart q (8 * qs.length)) (g2 : g 2 = BitVec.ofNat 64 qs.length) (g3 : g 3 = q) (g4 : g 4 = BitVec.ofNat 64 t.cut) (g5 : g 5 = r)
    (g18 : g 18 = gotAddr "malloc") (g34 : g 34 = gotAddr "free") (h : HAt x k c0 [] (fun _ _ ↦ True) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ gp gcap g', (t.groups qs).length ≤ gcap ∧ HAt x k c12 [(gp, 8 * gcap)] (F12 ⟨t.cut, t.groups qs, r, gp, gcap⟩) g' st2) ∨
      SubEnd ProverX64V3Clmul.Commit.CutTreeGroups.entryLabel st st2) st := by
  have hS' : Sg + x.F ≤ x.S := by rw [hF]; exact hS
  refine At2.walkReach hp h.at2 w0 ⟨rfl, trivial⟩ ⟨fun st1 hl hr0 ↦ ?_, trivial⟩
  have hb0 : (c0.regions g)[0]? = some (g 17, 136) := rfl
  have hbE : (c0.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
  obtain ⟨hp1, -⟩ := h.leaf hx (lim := []) hl.1 (by rw [hF]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := h.rsp hl.1 r0a
  obtain ⟨c1, c2⟩ := hx.callee hr hS' hh hdf
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 48 := (hl.1.regs .rdi _ r0b).trans (eval_ptr (env := c0.envAt k g st.data) hb0 48)
  have hrsi : (reg st1.data .rsi).toNat = t.cut := by
    rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r0c, gv (E := c0.envAt k g st.data) g4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrcx : (reg st1.data .rcx).toNat = qs.length := by
    rw [show reg st1.data .rcx = _ from hl.1.regs .rcx _ r0d, gv (E := c0.envAt k g st.data) g2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdx : reg st1.data .rdx = q := (hl.1.regs .rdx _ r0e).trans g3
  have ha := fun z (hz : InRange (g 17 + BitVec.ofNat 64 48) 24 z) ↦ h.frame_rng hx hr (Sg := Sg) hS' (o := 48) (n := 24) (by decide) (by rw [hF]; decide) hz
  have hfb := hx.frameB h.at2.fixed (i := 48) (by rw [hF]; decide)
  have hfx := hx.fb h.at2.fixed
  have hrs := hx.rsp
  have haw : NoWrap (g 17 + BitVec.ofNat 64 48) 24 := by unfold NoWrap; rw [hfb.2]; omega
  have hlen : 0 < qs.length := List.length_pos_iff.mpr hne
  have hpre : PositionsPre x.rt Sg σr t.cut qs st1.data := by
    refine ⟨c1, c2, hc, hrsi, hrcx, hne, ?_, ?_, ⟨fun z hz ↦ ?_, ?_⟩⟩
    · rw [hrdx]
      refine ⟨hQ.1, fun i hi ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt ?_ (hQ.2 i hi).1⟩
      have hw := ProverAsm.Bus.X64.wordAt_of_usizeAt (hQ.2 i hi)
      have e : ∀ j < 8, st1.data.dmem.get? (off q (8 * i) + BitVec.ofNat 64 j) = x.m0.dmem.get? (off q (8 * i) + BitVec.ofNat 64 j) := fun j hj ↦
        hp1.read hx (by rw [show off q (8 * i) = q + BitVec.ofNat 64 (8 * i) from rfl, shift_add]; exact hqR.2.2 _ (by omega))
      exact ⟨fun j hj ↦ by rw [e j hj]; exact hw.1 j hj, (wordOf_congr e).trans hw.2⟩
    · rw [hrdi]
      exact fun i hi ↦ (hp1.mapped (hx.st _ (ha _ (inRange_lt hi)).1).1).2
    · rw [hrdi, hrdx] at hz
      have off_ : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → 0 < n → (∀ i < n, ¬ scratchRet st1.data Sg (b + BitVec.ofNat 64 i)) → OffStack st1.data Sg b n := fun h1 h2 h3 ↦
        ⟨h1, ChunkWalk.apart_of h2 (by omega) fun i hi j hj e ↦ h3 i hi (by rw [e]; exact inRange_lt hj)⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · refine ⟨off_ haw (by show 0 < 24; decide) fun i hi ↦ (ha _ (inRange_lt hi)).2.1, fun i hi ho ↦ (hx.st _ (ha _ (inRange_lt hi)).1).1 (hh.own _ ho), fun l hl i hi hq ↦ (hx.st _ (ha _ hq).1).2 l hl i hi rfl⟩
      · obtain rfl := List.mem_singleton.mp hz
        refine ⟨off_ hqR.1 (by show 0 < 8 * qs.length; omega) fun i hi hs ↦ (hx.rd _ (hqR.2.2 i hi)).2 (.inl ((hx.low hr hS').2 hs)), fun i hi ho ↦ (hx.rd _ (hqR.2.2 i hi)).1 (hh.own _ ho), hqG⟩
    · rw [hrdi, hrdx]
      refine List.pairwise_pair.mpr (ChunkWalk.apart_of (by show 0 < 24; decide) (by show 0 < 8 * qs.length; omega) fun i hi j hj e ↦ ?_)
      exact (hx.rd _ (hqR.2.2 j hj)).2 (e ▸ (ha _ (inRange_lt hi)).1)
  have H := SubEnd.of hl.2.2.1 (h.call hx hl.1 hl.2.2 (B := c12) (Stp := Runtime.AllocAbort) (hgr σr t qs) hpre rfl (σ := []) (res := []) (resM := [(0, 48, 20), (0, 56, 21), (0, 64, 22)]) (lim := [])
    (clim := [(0, 48, 72)]) (hF.symm ▸ e0) (kp := []) (fun _ h ↦ h) h.regs (W := InRange (g 17 + BitVec.ofNat 64 48) 24) (fun z hz ↦ .inl (ha z hz).2.2)
    (P' := fun new' g' d ↦ ∃ gp gcap, new' = [(gp, 8 * gcap)] ∧ (t.groups qs).length ≤ gcap ∧ F12 ⟨t.cut, t.groups qs, r, gp, gcap⟩ g' d) fun d2 hq ↦ ?_)
  · refine H.mono fun st2 h2 ↦ h2.imp (fun ⟨new', h2⟩ ↦ ?_) (.pre hr0)
    obtain ⟨gp, gcap, rfl, e1, f2⟩ := h2.p
    exact ⟨gp, gcap, _, e1, HAt.imp h2 fun _ ↦ f2⟩
  · obtain ⟨σ', gp, gcap, hpost, hng, hlv, hfr, ⟨⟨gcap', u0, u1, u2, hle, -, -, -⟩, hU⟩, u0', hdf'⟩ := hq
    rw [hrdi] at hpost u0 u1 u2 u0'
    have e1 : gcap' = gcap := by
      have h1 := ProverAsm.Bus.X64.word_of_usizeAt u0
      have h2 := ProverAsm.Bus.X64.word_of_usizeAt u0'
      exact num_inj (h1.symm.trans h2) u0.1 u0'.1
    subst e1
    have hE := Eff.gain hx hr hS' hh hdf hpost hng hlv (fun c hc ↦ by obtain rfl := List.mem_singleton.mp hc; exact hfr) (fun z hz ↦ .inl (ha z hz).1) hdf'
    have g20 : gC [] [] [(0, 48, 20), (0, 56, 21), (0, 64, 22)] (c0.envAt k g st.data) d2 20 = BitVec.ofNat 64 gcap' := by
      show word d2.dmem ((c0.envAt k g st.data).base 0 + BitVec.ofNat 64 48) = _
      rw [hbE]; exact ProverAsm.Bus.X64.word_of_usizeAt u0
    have g21 : gC [] [] [(0, 48, 20), (0, 56, 21), (0, 64, 22)] (c0.envAt k g st.data) d2 21 = gp := by
      show word d2.dmem ((c0.envAt k g st.data).base 0 + BitVec.ofNat 64 56) = _
      rw [hbE, ← shift_add _ 48 8]
      exact (ProverAsm.Bus.X64.word_of_usizeAt u1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have g22 : gC [] [] [(0, 48, 20), (0, 56, 21), (0, 64, 22)] (c0.envAt k g st.data) d2 22 = BitVec.ofNat 64 (t.groups qs).length := by
      show word d2.dmem ((c0.envAt k g st.data).base 0 + BitVec.ofNat 64 64) = _
      rw [hbE, ← shift_add _ 48 16]
      exact ProverAsm.Bus.X64.word_of_usizeAt u2
    have hF12 : F12 ⟨t.cut, t.groups qs, r, gp, gcap'⟩ (gC [] [] [(0, 48, 20), (0, 56, 21), (0, 64, 22)] (c0.envAt k g st.data) d2) d2 :=
      { g5 := g5, g18 := g18, g34 := g34, g20 := g20, g21 := g21, hasG := usizesAt_has hU, g4 := g4, g22 := g22 }
    refine ⟨_, hE, (L.cut_shape _ _ _ _ _ _ _ _ _).good hF.symm (by decide) hx hE.hp ⟨?_, ?_, trivial⟩ trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ ↦ ⟨gp, gcap', rfl, hle, hF12⟩⟩
    · show In x.Rd (g 18) 8
      rw [g18]; exact hgot
    · show In x.Rd (g 34) 8
      rw [g34]; exact hgot'

end

/-! ## The contract -/

section
variable [Host] {rt : Runtime} {σ : RtState} {m : MachineData} {S k : Nat} {t : CutTree} {qs : List Nat}

/-- **What the precondition gives.** -/
theorem ok_of (h : PositionsPre rt S σ t.cut qs m) (hS : 128 ≤ S) : Ok (fx rt σ m S qs.length) ∧ qs.length < 2 ^ 62 ∧ In (fx rt σ m S qs.length).Rd (reg m .rdx) (8 * qs.length) ∧
    In (fx rt σ m S qs.length).Wr (reg m .rdi) 24 ∧ GotApart (reg m .rdx) (8 * qs.length) := by
  obtain ⟨hrt, hr, hc, -, -, hne, hq, hm, hR⟩ := h
  have hn : 0 < qs.length := List.length_pos_iff.mpr hne
  have hR' : Regions σ m S ([(reg m .rdx, 8 * qs.length)] ++ [(reg m .rdi, 24)]) := by
    refine ⟨fun r hr ↦ hR.1 r (by simpa [or_comm] using hr), List.pairwise_pair.mpr ?_⟩
    have := List.pairwise_pair.mp hR.2
    unfold Apart at this ⊢; omega
  have hmq : Mapped m.dmem (reg m .rdx) (8 * qs.length) := fun i hi ↦ by
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt (hq.2 (i / 8) (by omega))).1 (i % 8) (Nat.mod_lt _ (by decide))
    rwa [show (off (reg m .rdx) (8 * (i / 8)) : BitVec 64) = reg m .rdx + BitVec.ofNat 64 (8 * (i / 8)) from rfl, shift_add, Nat.div_add_mod] at this
  have hok := Fx.of_ok (rt := rt) (gots := ["malloc", "free"]) hrt hr hS (by decide) (by decide) hR' fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hmq
    · obtain rfl := List.mem_singleton.mp hr; exact hm
  refine ⟨hok, ?_, ?_, ?_, (hR'.1 _ List.mem_cons_self).2.2⟩
  · have h1 := (hR.1 (reg m .rdx, 8 * qs.length) (by simp)).1.1
    unfold NoWrap at h1
    simp only at h1
    by_contra hcon
    omega
  · obtain ⟨h1, h2, h3⟩ := in_region hR' (r := (reg m .rdx, 8 * qs.length)) List.mem_cons_self (by show 0 < 8 * qs.length; omega)
    exact ⟨h1, h2, fun i hi ↦ .inr ⟨_, List.mem_singleton_self _, inRange_lt hi⟩⟩
  · obtain ⟨h1, h2, h3⟩ := in_region hR' (r := (reg m .rdi, 24)) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by show 0 < 24; decide)
    exact ⟨h1, h2, fun i hi ↦ ⟨_, List.mem_singleton_self _, inRange_lt hi⟩⟩

/-- The ghosts of the GOT slots at the entry. -/
def gots (j : Nat) : BitVec 64 := if j = 34 then gotAddr "free" else gotAddr "malloc"

/-- **The entry is at the first cut.** -/
theorem enter (h : PositionsPre rt S σ t.cut qs m) (hS : 128 ≤ S) :
    ∃ g, HAt (fx rt σ m S qs.length) k c0 [] (fun _ _ ↦ True) g ⟨m, Host.addrOf k⟩ ∧ g 2 = BitVec.ofNat 64 qs.length ∧ g 3 = reg m .rdx ∧ g 4 = BitVec.ofNat 64 t.cut ∧ g 5 = reg m .rdi ∧
      g 18 = gotAddr "malloc" ∧ g 34 = gotAddr "free" := by
  have hok := (ok_of h hS).1
  obtain ⟨hrt, hr, hc, hrsi, hrcx, -, -, -, -⟩ := h
  have hp : Hp (fx rt σ m S qs.length) [] m := Hp.start (x := fx rt σ m S qs.length) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ (fun _ h ↦ absurd h List.not_mem_nil) hr.2
  have h18 : g0 (fx rt σ m S qs.length) gots 18 = gotAddr "malloc" := rfl
  have h34 : g0 (fx rt σ m S qs.length) gots 34 = gotAddr "free" := rfl
  have hR : HeapWalk.Regs (fx rt σ m S qs.length) c0 [] (g0 (fx rt σ m S qs.length) gots) :=
    (L0.cut_shape _ _ _ _ _ _ _ _ _).good rfl (by decide) hok hp ⟨by show In _ (g0 _ _ 18) 8; rw [h18]; exact Fx.of_got hrt (by decide) (by decide),
      by show In _ (g0 _ _ 34) 8; rw [h34]; exact Fx.of_got hrt (by decide) (by decide), trivial⟩ trivial trivial .nil trivial
  have hof : ∀ (r : Reg64) {n : Nat}, (reg m r).toNat = n → reg m r = BitVec.ofNat 64 n := fun r n h ↦ by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, .enter hok hp hR rfl rfl rfl (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) trivial, hof .rcx hrcx, rfl, hof .rsi hrsi, rfl, rfl, rfl⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl rfl
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inr (got_word hrt (by decide) (A := c0) (r := 1) (n := 8) rfl)
      · obtain rfl := List.mem_singleton.mp hw
        exact .inr (got_word hrt (by decide) (A := c0) (r := 2) (n := 8) rfl)
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Env.base_eq (show (c0.regions _)[1]? = some (_, 8) from rfl)
    · obtain rfl := List.mem_singleton.mp hp
      exact Env.base_eq (show (c0.regions _)[2]? = some (_, 8) from rfl)

/-- **`CutTree::group_positions`, its refused allocation by its call.** -/
theorem positions_named (hp : Placed code k) {Sg Sm Sf Sr : Nat} (hgr : GroupsSpec rt Sg) (hmal : MallocSpec rt Sm) (hfree : FreeSpec rt Sf)
    (hres : Runtime.ReserveStopFor Runtime.AllocAbort pcsReserveSym 8 8 rt Sr) (hSg : Sg + 128 ≤ S) (hSm : Sm + 128 ≤ S) (hSf : Sf ≤ S) (hSr : Sr + 128 ≤ S) (σ : RtState) (t : CutTree) (qs : List Nat)
    (hsm : ∀ q ∈ qs, q < 2 ^ 63) (hfew : qs.length * 2 ^ t.cut < 2 ^ 51) :
    SpecOrStage (positionsStage k) (Kraken.label! entryLabel) (PositionsPre rt S σ t.cut qs) (ListPost rt S σ (t.groupPositions qs)) := by
  intro m hpre
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨hok, hn60, hqR, hrW, hqG⟩ := ok_of hpre (by omega)
  obtain ⟨g, h0, g2, g3, g4, g5, g18, g34⟩ := enter (k := k) hpre (by omega)
  obtain ⟨hrt, -, hc, -, -, hne, hq, -, -⟩ := hpre
  have hsub : ∀ {l : Label} {s st : MachineState}, l ∈ [ProverX64V3Clmul.Commit.CutTreeGroups.entryLabel, pcsReserveSym] → SubEnd l s st → StageStop (positionsStage k) s st := fun hl ⟨c, r1, r2, r3, r4⟩ ↦
    .sub (d := growSub _) (List.mem_map_of_mem hl) r1 r2 ⟨r3, r4⟩
  have hgl := groups_length t qs
  have hfew' : (t.groups qs).length * 2 ^ t.cut < 2 ^ 51 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hgl) hfew
  have hv : ∀ gp gcap, (t.groups qs).length ≤ gcap → Ok' (fx rt σ m S qs.length) ⟨t.cut, t.groups qs, reg m .rdi, gp, gcap⟩ := fun gp gcap hcap ↦
    { ok := hok, F := rfl, c := hc, got := Fx.of_got hrt (by decide) (by decide), got' := Fx.of_got hrt (by decide) (by decide), r := hrW, n0 := groups_ne t hne, cap := hcap, few := hfew'
      end_ := fun j hj ↦ by
        show ((t.groups qs).getD j 0 + 1) * 2 ^ t.cut < 2 ^ 64
        rw [List.getD_eq_getElem _ _ hj]
        refine groups_end t hsm ?_ (List.getElem_mem _)
        by_contra hcon
        have h1 : 2 ^ 51 ≤ 2 ^ t.cut := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 1 * 2 ^ t.cut ≤ qs.length * 2 ^ t.cut := Nat.mul_le_mul_right _ (List.length_pos_iff.mpr hne)
        omega }
  refine (eventually_reaches (s0 hp hok rfl hne hn60 hc hgr hSg (Fx.of_got hrt (by decide) (by decide)) (Fx.of_got hrt (by decide) (by decide)) hq hqR hqG g2 g3 g4 g5 g18 g34 h0)).bind fun st2 ⟨h2, r2⟩ ↦ ?_
  rcases h2 with ⟨gp, gcap, g', hcap, h2⟩ | h2
  swap
  · exact .done _ (.inr (hsub List.mem_cons_self h2))
  have hv := hv gp gcap hcap
  refine (eventually_reaches (s12 hp hv h2)).bind fun st3 ⟨⟨g3, h3⟩, r3⟩ ↦ ?_
  refine (s61 hp hv hmal hSm h3).bind fun st4 ⟨⟨new', g4, h4⟩, hans⟩ ↦ ?_
  refine (eventually_reaches (s89 hp hv h4)).bind fun st5 ⟨h5, r5⟩ ↦ ?_
  have hans := hans.pre (r2.trans r3)
  rcases h5 with ⟨hz, hex, hr⟩ | ⟨w, hw, h5⟩
  · rw [hz] at hans
    have ha := hans.answered hr
    rw [h4.at2.pc] at ha
    exact .done _ (.inr (.lib (c := LibSite.c "malloc" (Host.addrOf (k + 89)) VecExit) List.mem_cons_self hex ha))
  refine (r110 hp hv hres hSr _ w st5 (Nat.le_refl _) h5).bind fun st6 h6 ↦ ?_
  rcases h6 with ⟨w, g6, h6⟩ | h6
  swap
  · exact .done _ (.inr (hsub (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (h6.pre (hans.reaches.trans r5))))
  refine (s152 hp hv hfree hSf h6).mono fun st7 ⟨e1, e2, e3, hp7, hs7, w0, w1, w2, hU⟩ ↦ .inl ⟨e1, e2, ?_⟩
  have f := h6.p
  obtain ⟨σ', h1, h2', h3', h4'⟩ := hp7.post hok rfl e3 hs7
  have hmem : (w.vp, 8 * w.cap) ∈ [(w.vp, 8 * w.cap)] := List.mem_singleton_self _
  have hsz := hp7.size hmem
  have hle : (t.groups qs).length * 2 ^ t.cut ≤ w.cap := by have := f.le; rw [f.lN] at this; exact this
  simp only at hsz
  have hnw := hp7.noWrap hmem
  have hUs : UsizesAt st7.data.dmem w.vp (t.groupPositions qs) := by
    rw [positions_eq]
    refine Has.usizes hU (fun i hi ↦ (hp7.byte hmem (inRange_lt (a := w.vp) (by show i < 8 * w.cap; have : i < 8 * ((t.groups qs).length * 2 ^ t.cut) := hi; omega))).1) ?_
    unfold NoWrap at hnw ⊢
    have : Cx.N ⟨t.cut, t.groups qs, reg m .rdi, gp, gcap⟩ = (t.groups qs).length * 2 ^ t.cut := rfl
    simp only at hnw; omega
  have hW : (fx rt σ m S qs.length).Wr = InRange (reg m .rdi) 24 := by
    funext q
    exact propext ⟨fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h, fun h ↦ ⟨_, List.mem_singleton_self _, h⟩⟩
  rw [hW] at h1
  have hU' : ∀ {a : BitVec 64} {n : Nat}, WordAt st7.data.dmem a 8 n → n < 2 ^ 64 → UsizeAt st7.data.dmem a n := fun h h' ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h h'
  have hl : (t.groupPositions qs).length = (t.groups qs).length * 2 ^ t.cut := by rw [positions_eq]; simp
  exact ⟨σ', w.vp, w.cap, h1, h2', h3', h4' _ hmem, ⟨⟨w.cap, hU' w0 (by omega), hU' w1 w.vp.isLt, by rw [hl]; exact hU' w2 (by show (t.groups qs).length * 2 ^ t.cut < _; omega), by rw [hl]; exact hle,
    by omega, hsz.2.2.1, f.al8⟩, hUs⟩, hU' w0 (by omega), hp7.2⟩

/-- **`CutTree::group_positions` meets its contract.** -/
theorem positions_spec (hp : Placed code k) {Sg Sm Sf Sr : Nat} (hgr : GroupsSpec rt Sg) (hmal : MallocSpec rt Sm) (hfree : FreeSpec rt Sf)
    (hres : Runtime.ReserveStopFor Runtime.AllocAbort pcsReserveSym 8 8 rt Sr) (hSg : Sg + 128 ≤ S) (hSm : Sm + 128 ≤ S) (hSf : Sf ≤ S) (hSr : Sr + 128 ≤ S) : GroupPositionsSpec rt S :=
  fun σ t qs h1 h2 ↦ (positions_named hp hgr hmal hfree hres hSg hSm hSf hSr σ t qs h1 h2).orAbort (allocStage_ok k _ _)

end

end

#guard_axioms positions_named

#guard_axioms positions_spec

end ProverX64V3Clmul.Whir.Open.Positions
