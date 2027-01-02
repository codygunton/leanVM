module

public import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Heavy

/-!
# The openings of a later level: the state at block `_712`

`opened_of`: the clauses of `AtOpened` from those of `AtQueried` and what the two calls gave: the rows' `Vec`, and the transcript with the opening, its openings' vector in its old block or in a new one.
-/

namespace ProverAsm.Whir.Rec.OpenLater

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Whir.Recursive (LevelState ligeroCommitExt)
open ProverAsm.Model.Transcript (Holds)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The words of the frame that the stretch writes: the two spans at 400, the opened rows' address, the opening's `Vec`, a word of the out-of-domain value, the result of `open`. -/
def wrote : List (Nat × Nat) := [(224, 232), (400, 408), (432, 440), (1168, 1192), (2560, 2568), (3136, 3184)]

end

public section

/-- The blocks of a `ProverState` whose openings' vector has one. -/
theorem blocks_split {p v : BitVec 64 × Nat} {es : List (BitVec 64 × Nat)} (h : 0 < v.2) : (⟨p, v, es⟩ : PsBufs).blocks = [p].filter (fun r ↦ 0 < r.2) ++ (v.1, 24 * v.2) :: es.filter fun r ↦ 0 < r.2 := by
  unfold PsBufs.blocks
  rw [show p :: (v.1, 24 * v.2) :: es = [p] ++ (v.1, 24 * v.2) :: es from rfl, List.filter_append, List.filter_cons_of_pos (a := (v.1, 24 * v.2)) (by show decide (0 < 24 * v.2) = true; exact decide_eq_true (by omega))]

theorem extRow_length : ∀ (n : Nat) (xs : List K), xs.length = 3 * n → (LeanVM.Protocol.Verifier.extRow xs).length = n
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, [], h => by simp at h
  | n + 1, [_], h => by simp at h; omega
  | n + 1, [_, _], h => by simp at h; omega
  | n + 1, a :: b :: c :: xs, h => by
    show (LeanVM.Protocol.Verifier.extRow xs).length + 1 = n + 1
    rw [extRow_length n xs (by simp only [List.length_cons] at h; omega)]

theorem rows_length (poly : Array E) (cols k rate : Nat) (qs : List Nat) :
    (qs.flatMap fun q ↦ LeanVM.Protocol.Verifier.extRow (ligeroCommitExt poly cols k rate q)).length = 2 ^ k * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append, ih, extRow_length (2 ^ k) _ (by simp [ligeroCommitExt, ProverAsm.Model.Whir.Recursive.ligeroRow]), List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- The names of the held blocks after the two calls differ. -/
theorem names_nodup {α : Type} [DecidableEq α] {B P P' own : List α} {old v r o : α} (h : (B ++ (P ++ old :: P')).Nodup) (hB : ∀ b ∈ B ++ (P ++ old :: P'), b ∈ own) (hr : r ∉ own) (ho : o ∉ own)
    (hro : r ≠ o) (hv : v = old ∨ v ∉ own ∧ v ≠ r ∧ v ≠ o) : (B ++ [r] ++ (P ++ v :: (P' ++ [o]))).Nodup := by
  have hB' : (∀ b ∈ B, b ∈ own) ∧ (∀ b ∈ P, b ∈ own) ∧ old ∈ own ∧ ∀ b ∈ P', b ∈ own := by
    refine ⟨fun b hb ↦ hB b (by simp [hb]), fun b hb ↦ hB b (by simp [hb]), hB old (by simp), fun b hb ↦ hB b (by simp [hb])⟩
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or] at h ⊢
  grind

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ5 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m m5 : MachineData} {lines5 : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E}

/-- **The state at block `_712`.** -/
theorem opened_of {sp : Sponge} {pb : PsBufs} {bytes : List UInt8} {opening rows : BitVec 64} {capO capR : Nat} {v : BitVec 64 × Nat} {xs : List E}
    (h : AtQueried rt S σ T pool wp tb cell sc a m0 σ1 own i level next before s z qs lam m) (hi : i ≠ 0)
    (hps : Holds s.ps.fs sp) (hpb : ∀ b ∈ pb.blocks, b ∈ own) (hnames : (levelBufs m0 m ++ (openedBufs a m0 i m ++ freshBufs m0 m ++ queryBufs m0 m) ++ pb.blocks.map (·.1)).Nodup)
    (hheld : ∀ q ∈ levelBufs m0 m ++ (openedBufs a m0 i m ++ freshBufs m0 m ++ queryBufs m0 m), ∃ n, (q, n) ∈ own) (hpv : 0 < pb.openings.2)
    (hN : 0 < before.mu - level.fold + level.logInvRate) (hN' : 0 < s.mu - next.fold + next.logInvRate)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ5 lines5
      ((v.1, 24 * v.2) :: ((rows, 24 * capR) :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb) m5)
    (hf : FrSame m0 recFrame (recFrame + 8 + 8) wrote m.dmem m5.dmem) (hs : OwnSame (own.filter fun x ↦ x ≠ vecBlock pb) m.dmem m5.dmem)
    (hr : (rows, 24 * capR) ∉ own) (ho : (opening, capO) ∉ own) (hro : (rows, 24 * capR) ≠ (opening, capO)) (hv : v = pb.openings ∨ (v.1, 24 * v.2) ∉ (rows, 24 * capR) :: (opening, capO) :: own)
    (hst : ProverStateAt m5.dmem a.ps sp s.ps.proof (s.ps.openings ++ [bytes]) ⟨pb.proof, v, pb.each ++ [(opening, capO)]⟩)
    (hxs : EsAt m5.dmem rows xs) (hxl : xs.length = 2 ^ level.fold * qs.length) (hx0 : 0 < xs.length) (hxc : xs.length ≤ capR) (hrl : xs.length < 2 ^ 64 ∧ capR < 2 ^ 64)
    (hptr : FrWord m0 224 rows.toNat m5) (h400 : FrWord m0 400 2 m5) (h432 : FrWord m0 432 0 m5) (h2560 : FrWord m0 2560 (eWord (oodSent s z) 2) m5)
    (h13 : (reg m5 .r13).toNat = capR) (h14 : (reg m5 .r14).toNat = xs.length) (h12 : reg m5 .r12 = 1) (h15 : reg m5 .r15 = fr m0 3136) :
    AtOpened rt S σ T pool wp tb cell sc a m0 σ5 ((v.1, 24 * v.2) :: ((rows, 24 * capR) :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb) i level next before
      { s with ps := s.ps.addMerkleOpening bytes } z qs lam xs m5 := by
  set own5 := (v.1, 24 * v.2) :: ((rows, 24 * capR) :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb with hown5
  have hk0 := h.base.kept
  obtain ⟨lines1, hk1⟩ := hk0
  have hspl : pb.blocks = [pb.proof].filter (fun r ↦ 0 < r.2) ++ vecBlock pb :: pb.each.filter fun r ↦ 0 < r.2 := blocks_split hpv
  have hvb : vecBlock pb ∈ pb.blocks := by rw [hspl]; simp
  have hvo := hpb _ hvb
  have hsub : ∀ b ∈ own.filter (fun x ↦ x ≠ vecBlock pb), b ∈ own5 := fun b hb ↦ by
    have := List.mem_filter.mp hb
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.1), this.2⟩)
  have hstay : Stays own (own.filter fun x ↦ x ≠ vecBlock pb) (levelBufs m0 m ++ (openedBufs a m0 i m ++ freshBufs m0 m ++ queryBufs m0 m)) := fun b hb hp ↦ by
    refine List.mem_filter.mpr ⟨hb, decide_eq_true fun he ↦ ?_⟩
    exact (List.nodup_append.mp hnames).2.2 _ hp _ (List.mem_map.mpr ⟨_, hvb, rfl⟩) (by rw [he])
  have hop : openedBufs a m0 i m = laterBufs m0 1680 m := by unfold openedBufs; rw [ite_eq_right hi]
  have hrsp : rspOf m5 = rspOf m := hk.rsp.trans hk1.rsp.symm
  have e0 := levelBufs_same hf (by decide) (by decide)
  have e1 := laterBufs_same hf (o := 1680) (by decide) (by decide)
  have e2 : freshBufs m0 m5 = freshBufs m0 m := by
    unfold freshBufs
    rw [frBuf_same hf (c := 2104) (p := 2112) (by decide) (by decide) (by decide) (by decide), laterBufs_same hf (o := 2688) (by decide) (by decide)]
  have e3 : queryBufs m0 m5 = queryBufs m0 m := by
    unfold queryBufs
    rw [frBuf_same hf (c := 1856) (p := 1864) (by decide) (by decide) (by decide) (by decide), frBuf_same hf (c := 2152) (p := 2160) (by decide) (by decide) (by decide) (by decide)]
  have hc0 : reg m5 .r13 ≠ 0 := fun h0 ↦ by
    rw [h0] at h13
    have h13 : 0 = capR := h13
    omega
  have hrw : BitVec.ofNat 64 (wordOf m5.dmem (fr m0 224) 8) = rows := by rw [hptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hopp := opened_keep hf hs hsub h.opened hi hN (by decide) (by decide) (hstay.sub fun p hp ↦ by rw [hop]; simp [hp])
  have hmsg := hopp.msg
  rw [ite_eq_right (fun hx ↦ hi hx.1)] at hmsg
  have mem5 : ∀ b ∈ own, b ≠ vecBlock pb → b ∈ own5 := fun b hb hn ↦ hsub b (List.mem_filter.mpr ⟨hb, decide_eq_true hn⟩)
  have hr5 : (rows, 24 * capR) ∈ own5 := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true fun he ↦ hr (he ▸ hvo)⟩)
  have ho5 : (opening, capO) ∈ own5 := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true fun he ↦ ho (he ▸ hvo)⟩)
  have hvl : 0 < v.2 := by
    have := hst.2.2.2.2.2.1
    rw [List.length_append, List.length_singleton] at this
    have : s.ps.openings.length + 1 ≤ v.2 := this
    omega
  have hocap : 0 < capO := (hk.la.2.2 _ (hk.own.live _ ho5)).2.2.2.2.1
  have hnew : (⟨pb.proof, v, pb.each ++ [(opening, capO)]⟩ : PsBufs).blocks = [pb.proof].filter (fun r ↦ 0 < r.2) ++ (v.1, 24 * v.2) :: (pb.each.filter (fun r ↦ 0 < r.2) ++ [(opening, capO)]) := by
    rw [blocks_split hvl, List.filter_append, List.filter_cons_of_pos (a := (opening, capO)) (by exact decide_eq_true hocap), List.filter_nil]
  obtain ⟨B, hB1, hB2⟩ := exists_blocks hheld
  rw [← hB1, ← List.map_append, hspl] at hnames
  have hBn := List.Nodup.of_map _ hnames
  have hBB : ∀ b ∈ B ++ ([pb.proof].filter (fun r ↦ 0 < r.2) ++ vecBlock pb :: pb.each.filter fun r ↦ 0 < r.2), b ∈ own := fun b hb ↦
    (List.mem_append.mp hb).elim (hB2 b) fun hb ↦ hpb b (hspl ▸ hb)
  have hfin := names_nodup (v := (v.1, 24 * v.2)) hBn hBB hr ho hro (by
    rcases hv with hv | hv
    · exact .inl (by rw [hv])
    · simp only [List.mem_cons, not_or] at hv
      exact .inr ⟨hv.2.2, hv.1, hv.2.1⟩)
  have hall : ∀ b ∈ B ++ [(rows, 24 * capR)] ++ ([pb.proof].filter (fun r ↦ 0 < r.2) ++ (v.1, 24 * v.2) :: (pb.each.filter (fun r ↦ 0 < r.2) ++ [(opening, capO)])), b ∈ own5 := by
    have hd := List.nodup_append.mp hBn
    have hd2 := List.nodup_append.mp hd.2.1
    intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (hb | rfl) | hb | rfl | hb | rfl
    · exact mem5 b (hB2 b hb) fun he ↦ hd.2.2 b hb _ (by simp) he
    · exact hr5
    · exact mem5 b (hBB b (by simp only [List.mem_append]; exact .inr (.inl hb))) fun he ↦ hd2.2.2 b hb _ List.mem_cons_self he
    · exact List.mem_cons_self
    · exact mem5 b (hBB b (by simp only [List.mem_append, List.mem_cons]; exact .inr (.inr (.inr hb)))) fun he ↦ (List.nodup_cons.mp hd2.2.1).1 (he ▸ hb)
    · exact ho5
  have hfinal := map_nodup hk.own hk.la hall hfin
  rw [List.map_append, List.map_append, hB1, ← hnew, List.map_singleton] at hfinal
  have hbufs : (if i = 0 then [] else laterBufs m0 1680 m5) ++ freshBufs m0 m5 ++ queryBufs m0 m5 ++ (if reg m5 .r13 = 0 then [] else [BitVec.ofNat 64 (wordOf m5.dmem (fr m0 224) 8)]) =
      openedBufs a m0 i m ++ freshBufs m0 m ++ queryBufs m0 m ++ [rows] := by
    rw [ite_eq_right hi, ite_eq_right hc0, e1, e2, e3, hrw, hop]
  exact
    { base :=
        { kept := ⟨_, hk⟩
          fixed := fixed_keep hf h.base.fixed hrsp (by decide) (by decide)
          inTask := hf.frWord h.base.inTask (by decide) (by decide)
          transcript := by
            refine ⟨sp, _, hps, hst, fun b hb ↦ hall b (List.mem_append_right _ (hnew ▸ hb)), ?_, fun q hq ↦ ?_⟩
            · rw [hbufs, e0, ← List.append_assoc]
              exact hfinal
            · rw [hbufs, e0, ← List.append_assoc, ← hB1, show [rows] = [(rows, 24 * capR)].map (·.1) from rfl, ← List.map_append] at hq
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
              exact ⟨b.2, hall b (List.mem_append_left _ hb)⟩
          tables := tables_keep hf hs hsub h.base.tables h.base.capW (by decide) (by decide) (hstay.sub fun p hp ↦ List.mem_append_left _ hp)
          capW := h.base.capW.imp fun c hc ↦ ⟨hc.1, hf.frWord hc.2 (by decide) (by decide)⟩
          none := fun h0 ↦ absurd h0 hi }
      opened := fun _ ↦ hopp
      sizes := sizes_keep hf ⟨h.sizes.size, h.sizes.log, h.sizes.lz, h.sizes.domain, h.sizes.next⟩ (by decide) (by decide)
      queried := queried_keep hf hs hsub h.queried hN' (by decide) (by decide) (hstay.sub fun p hp ↦ by
        rcases List.mem_append.mp hp with hp | hp <;> simp [hp])
      freshRows := ⟨hf.frWord h.freshRows.1 (by decide) (by decide), hf.frWord h.freshRows.2 (by decide) (by decide)⟩
      noMsg := hmsg
      value0 := hf.frWord h.value0 (by decide) (by decide)
      value1 := hf.frWord h.value1 (by decide) (by decide)
      value2 := h2560
      len := hxl
      rowsLen := h14
      rowsCap := by rw [h13]; exact hxc
      rowsAt := ⟨rows, hptr, hxs, .inr ⟨_, hr5, rfl, Nat.mul_le_mul_left _ hxc⟩⟩
      span := ⟨h400, h432⟩
      one := h12
      r15 := h15 }

end

end

end ProverAsm.Whir.Rec.OpenLater
