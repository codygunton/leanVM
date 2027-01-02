module

public import ProverX64V3Clmul.Whir.Open.Groups.Calls
import ProverAsm.Heavy

/-!
# `CutTree::groups` meets its contract

`groups_named`: a run returns with the groups, or its `malloc` was refused. `groups_spec`: the same without the call's name.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Commit.CutTreeGroups (code entryLabel)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverX64V3Clmul.Runtime (SpecOrAbort)

set_option Elab.async false

@[expose] public section

/-- The call of `groups` at `m`. -/
def fx [Kraken.Labels] (rt : Runtime) (σ : RtState) (m : MachineData) (S n : Nat) : Fx := Fx.of rt σ m S 64 ["malloc"] [(reg m .rdx, 8 * n)] [(reg m .rdi, 24)]

def cx (m : MachineData) (c : Nat) (qs : List Nat) (p : BitVec 64) : Cx := ⟨qs.length, c, fun i ↦ qs.getD i 0, reg m .rdx, reg m .rdi, p⟩

end

public section

section
variable [Host] {rt : Runtime} {σ : RtState} {m : MachineData} {S S0 k : Nat} {t : ProverAsm.Model.Merkle.CutTree} {qs : List Nat}

/-- **What the precondition gives.** -/
theorem ok_of (h : PositionsPre rt S σ t.cut qs m) (hS : 64 ≤ S) (p : BitVec 64) : Ok' (fx rt σ m S qs.length) (cx m t.cut qs p) ∧ 8 * qs.length < 2 ^ 64 := by
  obtain ⟨hrt, hr, hc, -, -, hne, hq, hm, hR⟩ := h
  have hn : 0 < qs.length := List.length_pos_iff.mpr hne
  have hR' : Regions σ m S ([(reg m .rdx, 8 * qs.length)] ++ [(reg m .rdi, 24)]) := by
    refine ⟨fun r hr ↦ hR.1 r (by simpa [or_comm] using hr), List.pairwise_pair.mpr ?_⟩
    have := List.pairwise_pair.mp hR.2
    unfold Apart at this ⊢; omega
  have hmq : Mapped m.dmem (reg m .rdx) (8 * qs.length) := fun i hi ↦ by
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt (hq.2 (i / 8) (by omega))).1 (i % 8) (Nat.mod_lt _ (by decide))
    rwa [show (off (reg m .rdx) (8 * (i / 8)) : BitVec 64) = reg m .rdx + BitVec.ofNat 64 (8 * (i / 8)) from rfl, shift_add, Nat.div_add_mod] at this
  have hok := Fx.of_ok (rt := rt) (gots := ["malloc"]) hrt hr hS (by decide) (by decide) hR' fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hmq
    · obtain rfl := List.mem_singleton.mp hr; exact hm
  refine ⟨⟨hok, rfl, hn, hc, Fx.of_got hrt (by decide) (by decide), ?_, ?_, fun j hj ↦ ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := in_region hR' (r := (reg m .rdx, 8 * qs.length)) List.mem_cons_self (by show 0 < 8 * qs.length; omega)
    exact ⟨h1, h2, fun i hi ↦ .inr ⟨_, List.mem_singleton_self _, inRange_lt hi⟩⟩
  · obtain ⟨h1, h2, h3⟩ := in_region hR' (r := (reg m .rdi, 24)) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by show 0 < 24; decide)
    exact ⟨h1, h2, fun i hi ↦ ⟨_, List.mem_singleton_self _, inRange_lt hi⟩⟩
  · exact usizesAt_has hq j hj
  · have h1 := (hR.1 (reg m .rdx, 8 * qs.length) (by simp)).1
    have h2 := h1.1; have h3 := h1.2
    have := hrt.1.1; have := hrt.1.2.1
    unfold NoWrap at h2
    unfold Apart at h3
    rw [ChunkWalk.toNat_sub hrt.1.1] at h3
    simp only at h2 h3
    omega

/-- **The entry is at the first cut.** -/
theorem enter (h : PositionsPre rt S σ t.cut qs m) (hS : 64 ≤ S) :
    ∃ g, HAt (fx rt σ m S qs.length) k c0 [] (fun _ _ ↦ True) g ⟨m, Host.addrOf k⟩ ∧ g 2 = BitVec.ofNat 64 qs.length ∧ g 3 = reg m .rdx ∧ g 4 = BitVec.ofNat 64 t.cut ∧ g 5 = reg m .rdi ∧
      g 18 = gotAddr "malloc" := by
  have hok := (ok_of h hS 0).1
  obtain ⟨hrt, hr, hc, hrsi, hrcx, -, -, -, -⟩ := h
  have hp : Hp (fx rt σ m S qs.length) [] m := Hp.start (x := fx rt σ m S qs.length) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ (fun _ h ↦ absurd h List.not_mem_nil) hr.2
  have h18 : g0 (fx rt σ m S qs.length) (fun _ ↦ gotAddr "malloc") 18 = gotAddr "malloc" := rfl
  have hR : Regs (fx rt σ m S qs.length) c0 [] (g0 (fx rt σ m S qs.length) fun _ ↦ gotAddr "malloc") :=
    (L0.cut_shape _ _ _ _ _ _ _ _ _).good rfl (by decide) hok.ok hp ⟨by show In _ (g0 _ _ 18) 8; rw [h18]; exact hok.got, trivial⟩ trivial trivial .nil trivial
  have hof : ∀ (r : Reg64) {n : Nat}, (reg m r).toNat = n → reg m r = BitVec.ofNat 64 n := fun r n h ↦ by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, .enter hok.ok hp hR rfl rfl rfl (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) trivial, hof .rcx hrcx, rfl, hof .rsi hrsi, rfl, rfl⟩
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp hw
      exact .inr (got_word hrt (by decide) (A := c0) (r := 1) (n := 8) rfl)
  · obtain rfl := List.mem_singleton.mp hp
    exact Env.base_eq (show (c0.regions _)[1]? = some (_, 8) from rfl)

/-- **`CutTree::groups`, its refused allocation by its call.** -/
theorem groups_named (hp : Placed code k) (hmal : MallocSpec rt S0) (hsort : Sorts.UsizeSpec rt S0) (hS : S0 + 64 ≤ S) (σ : RtState) (t : ProverAsm.Model.Merkle.CutTree) (qs : List Nat) :
    SpecOrStage (groupsStage k) (Kraken.label! entryLabel) (PositionsPre rt S σ t.cut qs) (ListPost rt S σ (t.groups qs)) := by
  intro m hpre
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hok := fun p ↦ (ok_of hpre (by omega) p).1
  have hlt := (ok_of hpre (by omega) 0).2
  obtain ⟨g, h0, g2, g3, g4, g5, g18⟩ := enter (k := k) hpre (by omega)
  have hv := hok 0
  refine (s0 (v := cx m t.cut qs 0) hp hv.ok rfl hv.n0 hlt hmal hS hv.got g2 g3 g4 g5 g18 h0).bind fun st2 ⟨⟨new', g', h2⟩, hans⟩ ↦ ?_
  refine (s17 (v := cx m t.cut qs 0) hp hv.n0 hlt hv.c (fun p _ ↦ hok p) h2).bind fun st3 h3 ↦ ?_
  rcases h3 with ⟨hz, hex, hr⟩ | ⟨p, ⟨hp0, hp8⟩, hn, h3⟩
  · rw [hz] at hans
    have ha := hans.answered hr
    rw [h2.at2.pc] at ha
    exact .done _ (.inr (.lib (c := LibSite.c "malloc" (Host.addrOf (k + 17)) VecExit) List.mem_cons_self hex ha))
  have hw : Ok' (fx rt σ m S qs.length) (cx m t.cut qs p) := hok p
  have hdone : Eventually (step1 Host.exe) (Done (fx rt σ m S qs.length) k (cx m t.cut qs p)) st3 := h3.elim
    (fun ⟨g3, h3⟩ ↦ (s79 hp hw hn hsort hS h3).bind fun st4 ⟨F, h4⟩ ↦ r139 hp hw hn _ 1 F st4 (Nat.le_refl _) h4) fun h3 ↦ .done _ h3
  refine hdone.bind fun st4 ⟨w, F, G, g4, h4⟩ ↦ (s110 hp hw h4 hn).mono fun st5 ⟨e1, e2, e3, hp5, hs5, w0, w1, w2, hG⟩ ↦ .inl ⟨e1, e2, ?_⟩
  have f := h4.p
  obtain ⟨σ', h1, h2', h3', h4'⟩ := hp5.post hw.ok rfl e3 hs5
  have hmem : (p, 8 * qs.length) ∈ (cx m t.cut qs p).new := List.mem_singleton_self _
  have hgr := Kept.groups t f.srt f.kept rfl fun i hi ↦ by show (qs.getD i 0) >>> t.cut = _; rw [List.getD_eq_getElem _ _ hi]
  have hwn := f.kept.le
  have hsz := hp5.size hmem
  have hU : UsizesAt st5.data.dmem p (t.groups qs) := by
    rw [← hgr]
    have hwn' : w ≤ qs.length := hwn
    have hnw := (pn hp5).1
    refine Has.usizes (fun j hj ↦ hG j (Nat.lt_of_lt_of_le hj hwn)) (fun i hi ↦ (hp5.byte hmem (inRange_lt (a := p) (by show i < 8 * qs.length; omega))).1) ?_
    unfold NoWrap at hnw ⊢
    have : (cx m t.cut qs p).p = p := rfl
    have : (cx m t.cut qs p).n = qs.length := rfl
    simp only at *; omega
  have hn' : qs.length < 2 ^ 60 := hn
  have hwn' : w ≤ qs.length := hwn
  have hW : (fx rt σ m S qs.length).Wr = InRange (reg m .rdi) 24 := by
    funext q
    exact propext ⟨fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h, fun h ↦ ⟨_, List.mem_singleton_self _, h⟩⟩
  rw [hW] at h1
  have hU' : ∀ {a : BitVec 64} {n : Nat}, WordAt st5.data.dmem a 8 n → n < 2 ^ 64 → UsizeAt st5.data.dmem a n := fun h h' ↦ ProverAsm.Bus.X64.usizeAt_of_wordAt h h'
  have hl : (t.groups qs).length = w := by rw [← hgr]; simp
  exact ⟨σ', p, qs.length, h1, h2', h3', h4' _ hmem, ⟨⟨qs.length, hU' w0 (by omega), hU' w1 p.isLt, by rw [hl]; exact hU' w2 (by omega), by rw [hl]; exact hwn, by omega, hp0, hp8⟩, hU⟩,
    hU' w0 (by omega), hp5.2⟩

/-- **`CutTree::groups` meets its contract.** -/
theorem groups_spec (hp : Placed code k) (hmal : MallocSpec rt S0) (hsort : Sorts.UsizeSpec rt S0) (hS : S0 + 64 ≤ S) : GroupsSpec rt S := fun σ t qs ↦
  (groups_named hp hmal hsort hS σ t qs).orAbort ⟨fun s hs st h ↦ by obtain rfl := List.mem_singleton.mp hs; exact .of_raw h.1 h.2, fun _ h ↦ absurd h List.not_mem_nil, rfl, rfl⟩

end

end

#guard_axioms groups_named

#guard_axioms groups_spec

end ProverX64V3Clmul.Whir.Open.Groups
