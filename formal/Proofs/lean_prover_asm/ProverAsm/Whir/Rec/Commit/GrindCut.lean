module

public import ProverAsm.Whir.Rec.Commit.EncodeAll
public import ProverAsm.Whir.Rec.Commit.SendAll
public import ProverAsm.Whir.Rec.Kit.GrindBack
public import ProverAsm.Whir.Rec.Kit.OpenedZero
import ProverAsm.Heavy

/-!
# A level's next commitment: the cut at the call of `grind`

`grind_cut`: the cut `AtGrind` from the cut `AtCommit`, the new commitment, and what the code sent.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 Kraken.X64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- All ranges of the frame that the stretch writes. -/
def frsAll : List (Nat × Nat) := frsF ++ frsG ++ frsR ++ frsS

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' σ2 σ3 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m m2 m3 : MachineData} {own : List (BitVec 64 × Nat)} {i : Nat} {level next : Whir.Level} {before s s' : LevelState} {l2 l3 : Nat → BitVec 64 × Nat} {pb : PsBufs}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The state at the call of `grind`.** `N4`: the blocks of the new commitment, `own ++` those of the cut before; `m`, `m2`, `m3`: the states at 2456, 2818 and 3209. -/
theorem grind_cut (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (h1 : 1 ≤ level.logInvRate) (h2 : 1 ≤ next.logInvRate) (hC : AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s m)
    {sp : Sponge} {pf : List UInt8} {os : List (List UInt8)} (hps : ProverStateAt m.dmem a.ps sp pf os pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (levelBufs m0 m ++ openedBufs a m0 i m ++ pb.blocks.map (·.1)).Nodup)
    (hA : ∀ q ∈ levelBufs m0 m ++ openedBufs a m0 i m, ∃ n, (q, n) ∈ own) {w ev tb' nodes buf : BitVec 64} {c1 c2 c3 c4 c5 : Nat}
    (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem own recFrame σ2 l2 ((nodes, c1) :: (w, c2) :: (ev, c3) :: (tb', c4) :: own) (frsF ++ frsG ++ frsR) m2)
    (hcom : CommitmentHeld ((nodes, c1) :: (w, c2) :: (ev, c3) :: (tb', c4) :: own) (fr m0 2688) ⟨ev, tb', nodes⟩ s.p (s.mu - next.fold) next m2) (hcb : CodewordBuf m2.dmem (fr m0 2688) = some (w, c2)) (hrows : NewRows m0 s next m2)
    (hz : RecSizes m0 i level s m2) {v : VecHdr}
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ3 l3 (((buf, c5) :: without ((nodes, c1) :: (w, c2) :: (ev, c3) :: (tb', c4) :: own) ((hdrOf pb.proof).block 1)) ++ v.block 1) m3)
    (hf : FrSame m0 recFrame frN frsS m2.dmem m3.dmem) (ho : OwnSame (without ((nodes, c1) :: (w, c2) :: (ev, c3) :: (tb', c4) :: own) ((hdrOf pb.proof).block 1)) m2.dmem m3.dmem)
    {z : List E} (heq : VecHeld [(buf, c5)] m3.dmem (fr m0 2104) (eqTable z).toList) (hz0 : 0 < (eqTable z).toList.length)
    (rdi : reg m3 .rdi = a.ps) (r14 : reg m3 .r14 = BitVec.ofNat 64 (eWord (oodSent s z) 0)) (r13 : reg m3 .r13 = BitVec.ofNat 64 (eWord (oodSent s z) 2)) (v1 : FrWord m0 1944 (eWord (oodSent s z) 1) m3)
    (r15 : reg m3 .r15 = fr m0 3136) (r12 : reg m3 .r12 = 1) (rbx : reg m3 .rbx = fr m0 336) (hvb : (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length)
    {sp' : Sponge} {pf' : List UInt8} {os' : List (List UInt8)} (hps' : ProverStateAt m3.dmem a.ps sp' pf' os' (withProof pb v)) (hh : Holds s'.ps.fs sp') (e1 : s'.ps.proof = pf') (e2 : s'.ps.openings = os')
    (e3 : s'.mu = s.mu) (e4 : s'.p = s.p) (e5 : s'.w = s.w) (e6 : s'.rs = s.rs) :
    AtGrind rt S σ T pool wp tb cell sc a m0 σ3 (((buf, c5) :: without ((nodes, c1) :: (w, c2) :: (ev, c3) :: (tb', c4) :: own) ((hdrOf pb.proof).block 1)) ++ v.block 1) i level next before s' z m3 := by
  have hN : 0 < s.mu - next.fold + next.logInvRate := by omega
  generalize hoA : (nodes, c1) :: (w, c2) :: (ev, c3) :: (tb', c4) :: own = ownA at *
  generalize hblk : (hdrOf pb.proof).block 1 = blk at *
  have hsubA : ∀ b ∈ own, b ∈ ownA := fun b hb ↦ hoA ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
  have hndA : ownA.Nodup := own_nodup hM.kept.own hM.kept.la
  -- the names of the blocks
  obtain ⟨bsA, hbA, hbA'⟩ := exists_blocks hA
  have hn1 : (bsA ++ pb.blocks).Nodup := List.Nodup.of_map (·.1) (by rw [List.map_append, hbA]; exact hnd)
  have hn2 : ([(nodes, c1), (w, c2), (ev, c3), (tb', c4)] ++ (bsA ++ pb.blocks)).Nodup := by
    have hx : ([(nodes, c1), (w, c2), (ev, c3), (tb', c4)] ++ own).Nodup := by rw [← hoA] at hndA; exact hndA
    obtain ⟨x1, -, x3⟩ := List.nodup_append.mp hx
    exact List.nodup_append.mpr ⟨x1, hn1, fun x hx y hy ↦ x3 x hx y ((List.mem_append.mp hy).elim (hbA' y) (hbl y))⟩
  have hm2 : ∀ b ∈ [(nodes, c1), (w, c2), (ev, c3), (tb', c4)] ++ (bsA ++ pb.blocks), b ∈ ownA := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · rw [← hoA]; exact List.mem_append_left own hb
    · exact hsubA b ((List.mem_append.mp hb).elim (hbA' b) (hbl b))
  have hn3 := map_nodup hM.kept.own hM.kept.la hm2 hn2
  rw [List.map_append, List.map_append, hbA, ← List.append_assoc] at hn3
  have hk3 : OwnOk S m0 σ3 (without ownA blk ++ v.block 1) := ⟨fun b hb ↦ hk.own.live b (List.mem_cons_of_mem _ hb), (List.pairwise_cons.mp hk.own.apart).2, fun b hb ↦ hk.own.stack b (List.mem_cons_of_mem _ hb)⟩
  have hps2 : ProverStateAt m2.dmem a.ps sp pf os pb := Eqs.proverState (fun j hj ↦ hM.state _ (inRange_lt' hj)) hM.same hbl hps
  obtain ⟨n1, n2, n3, n4⟩ := names_swap hps2 (fun b hb ↦ hsubA b (hbl b hb)) hn3 (fun q hq ↦ by
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact ⟨b.2, hm2 b (List.mem_append_left _ hb)⟩
    · obtain ⟨n, hn⟩ := hA q hq
      exact ⟨n, hsubA _ hn⟩) (hblk ▸ hk3) hk.la (hblk ▸ hvb)
  rw [hblk] at n2 n3 n4
  -- what the whole stretch keeps
  have hfa : FrSame m0 recFrame frN frsAll m.dmem m3.dmem := hM.frame.trans hf
  have hmid : ∀ b ∈ without own blk, b ∈ without ownA blk := fun b hb ↦ mem_without.mpr ⟨hsubA b (mem_without.mp hb).1, (mem_without.mp hb).2⟩
  have hsa : OwnSame (without own blk) m.dmem m3.dmem := (hM.same.sub fun b hb ↦ (mem_without.mp hb).1).trans (ho.sub hmid)
  have hsub : ∀ b ∈ without ownA blk, b ∈ ((buf, c5) :: without ownA blk) ++ v.block 1 := fun b hb ↦ List.mem_append_left _ (List.mem_cons_of_mem _ hb)
  have hst : Stays own (without own blk) (levelBufs m0 m ++ openedBufs a m0 i m) := fun b hb hq ↦ mem_without.mpr ⟨hb, (mem_without.mp (n3 b (hsubA b hb) (List.mem_append_right _ hq))).2⟩
  have hsub' : ∀ b ∈ without own blk, b ∈ ((buf, c5) :: without ownA blk) ++ v.block 1 := fun b hb ↦ hsub b (hmid b hb)
  obtain ⟨cw, hc0, hcw⟩ := hC.base.capW
  obtain ⟨_, hk0⟩ := hC.base.kept
  have c1680 : clear frsAll 1680 176 = true := by decide +kernel
  have hlev : levelBufs m0 m3 = levelBufs m0 m := levelBufs_same hfa (by decide +kernel) (by decide)
  have hopn : openedBufs a m0 i m3 = openedBufs a m0 i m := by
    unfold openedBufs
    split
    · rfl
    · exact laterBufs_same hfa (by decide +kernel) (by decide)
  have hlat2 : laterBufs m0 2688 m2 = [w, ev, tb', nodes] := by
    obtain ⟨cw, x1, x2, -⟩ := hcom.regs hN
    obtain rfl := Option.some.inj (x1.symm.trans hcb)
    exact x2
  have hlat : laterBufs m0 2688 m3 = [w, ev, tb', nodes] := (laterBufs_same hf (by decide +kernel) (by decide)).trans hlat2
  obtain ⟨q, hq, hqo⟩ := id heq
  obtain rfl : buf = q := by
    rcases hqo with h | ⟨b, hb, h, -⟩
    · omega
    · rw [← h, List.mem_singleton.mp hb]
  have hbuf : frBuf m0 2104 2112 m3 = [buf] := by
    unfold frBuf
    rw [show 2112 = 2104 + 8 from rfl, fr_off]
    exact bufAt_vec hz0 hq.1
  have hfresh : freshBufs m0 m3 = [buf, w, ev, tb', nodes] := by
    unfold freshBufs
    rw [hbuf, hlat]
    rfl
  have hbufn : ∀ q, (∃ n, (q, n) ∈ without ownA blk ++ v.block 1) → buf ≠ q := fun q ⟨n, hn⟩ e ↦ by
    have hnn := own_nodup hk.own hk.la
    have := own_inj hk.own hk.la (b := (buf, c5)) (b' := (q, n)) List.mem_cons_self (List.mem_cons_of_mem _ hn) e
    exact (List.nodup_cons.mp hnn).1 (this ▸ hn)
  refine ⟨⟨⟨l3, hk⟩, fixed_keep hfa hC.base.fixed (hk.rsp.trans hk0.rsp.symm) (by decide +kernel) (by decide), hfa.frWord hC.base.inTask (by decide +kernel) (by decide), ⟨sp', withProof pb v, hh, by rw [e1, e2]; exact hps', fun b hb ↦ List.mem_cons_of_mem _ (n4 b hb), ?_, ?_⟩, ?_,
    ⟨cw, hc0, hfa.frWord hcw (by decide +kernel) (by decide)⟩, fun h0 ↦ hfa.frWord (hC.base.none h0) (by decide +kernel) (by decide)⟩, ?_, ?_, ?_, ⟨⟨ev, tb', nodes⟩, ?_⟩, ?_, rdi, ?_, ?_, ?_, r12, rbx, r15, hfa.frWord hC.index (by decide +kernel) (by decide)⟩
  · rw [hlev, hopn, hfresh]
    have hall : (buf :: ((([(nodes, c1), (w, c2), (ev, c3), (tb', c4)].map (·.1)) ++ (levelBufs m0 m ++ openedBufs a m0 i m)) ++ (withProof pb v).blocks.map (·.1))).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, n1⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, hn⟩ := n2 _ hx
        exact hbufn _ ⟨n, List.mem_append_left _ hn⟩ rfl
      · obtain ⟨b, hb, e⟩ := List.mem_map.mp hx
        exact hbufn _ ⟨b.2, n4 b hb⟩ e.symm
    refine (List.Perm.nodup_iff (List.perm_iff_count.mpr fun x ↦ ?_)).mp hall
    simp only [List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]
    omega
  · rw [hlev, hopn, hfresh]
    intro q hq
    have hx : q = buf ∨ q ∈ ([(nodes, c1), (w, c2), (ev, c3), (tb', c4)].map (·.1)) ++ (levelBufs m0 m ++ openedBufs a m0 i m) := by
      rcases List.mem_append.mp hq with h | h
      · exact .inr (List.mem_append_right _ (List.mem_append_left _ h))
      · rcases List.mem_append.mp h with h | h
        · exact .inr (List.mem_append_right _ (List.mem_append_right _ h))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact .inl rfl
          all_goals exact .inr (List.mem_append_left _ (by simp))
    rcases hx with rfl | hx
    · exact ⟨c5, List.mem_cons_self⟩
    · obtain ⟨n, hn⟩ := n2 q hx
      exact ⟨n, hsub _ hn⟩
  · have := tables_keep hfa hsa hsub' hC.base.tables hC.base.capW (by decide +kernel) (by decide) (hst.sub fun p hp ↦ List.mem_append_left _ hp)
    unfold TablesHeld at this ⊢
    rw [e4, e5, e6]
    exact this
  · rw [e3]
    have hso : Stays own (without own blk) (openedBufs a m0 i m) := hst.sub fun p hp ↦ List.mem_append_right _ hp
    unfold openedBufs at hso
    by_cases h0 : i = 0
    · subst h0
      obtain ⟨l1, hk1⟩ := hC.base.kept
      rw [ite_eq_left rfl] at hso
      exact opened_zero_keep hE hk1 hk hfa hsa hsub' hC.opened (by decide +kernel) (by decide) hso
    · rw [ite_eq_right h0] at hso
      exact opened_keep hfa hsa hsub' hC.opened h0 (by omega) (by decide +kernel) (by decide) hso
  · have := sizes_keep hf hz (by decide +kernel) (by decide)
    exact ⟨e3 ▸ this.size, e3 ▸ this.log, e3 ▸ this.lz, e3 ▸ this.domain, this.next⟩
  · exact vecHeld_sub heq fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact List.mem_cons_self
  · rw [e3, e4]
    refine commitment_keep hf ho hsub hcom hN (by decide +kernel) (by decide) (n3.sub fun p hp ↦ List.mem_append_left _ ?_)
    rw [hlat2] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  · unfold NewRows
    rw [e3]
    exact ⟨hf.frWord hrows.1 (by decide +kernel) (by decide), hf.frWord hrows.2 (by decide +kernel) (by decide)⟩
  all_goals
    have es : oodSent s' z = oodSent s z := by unfold oodSent; rw [e4]
    rw [es]
  · rw [r14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (eWord_lt _ _)]
  · exact v1
  · rw [r13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (eWord_lt _ _)]

end

end

#guard_axioms grind_cut

end ProverAsm.Whir.Rec.Commit
