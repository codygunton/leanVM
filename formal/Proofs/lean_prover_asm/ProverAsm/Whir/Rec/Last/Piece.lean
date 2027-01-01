module

public import ProverAsm.Whir.Rec.Grind.Piece
public import ProverAsm.Whir.Rec.Kit.ScalarHeld
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The state between two calls of the last level

- `LastPiece`: what each return between the cuts 7680 and 7712 has; `qb` are the queries' buffers so far. `LastPiece.step`: in a later memory. `LastPiece.grown`: after a call that adds to the proof.
- `sent`: the model's transcript after scalars.
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (ProverStateAt PsBufs proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Grind
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState play)
open ProverAsm.Model.Transcript (Holds ProverState)

@[expose] public section

/-- **The state at a return between the two cuts.** -/
structure LastPiece [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (i : Nat) (level : Whir.Level)
    (before s : LevelState) (σ' : RtState) (own : List (BitVec 64 × Nat)) (qb : List (BitVec 64)) (sp : Sponge) (pf : List UInt8) (m : MachineData) : Prop where
  base : SpBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m ++ qb) i s sp pf s.ps.openings m
  opened : RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  sizeAt : FrWord m0 88 (2 ^ s.mu) m
  r12 : (reg m .r12).toNat = i
  tag : WordAt m.dmem (fr m0 1680) 8 (reg m .r14).toNat

/-- The transcript after the scalars `xs`. -/
def sent (π : KeccakState → KeccakState) : List E → ProverState → ProverState
  | [], ps => ps
  | x :: xs, ps => sent π xs (ps.addScalar π x)

end

public section

section
variable {π : KeccakState → KeccakState}

theorem play_sent (xs : List E) : ∀ ps : ProverState, play π (Script.sendList xs) ps = some ((), sent π xs ps) := by
  induction xs with
  | nil => exact fun _ ↦ rfl
  | cons x xs ih => exact fun ps ↦ ih (ps.addScalar π x)

theorem sent_openings (xs : List E) : ∀ ps : ProverState, (sent π xs ps).openings = ps.openings := by
  induction xs with
  | nil => exact fun _ ↦ rfl
  | cons x xs ih => exact fun ps ↦ (ih (ps.addScalar π x)).trans (ProverAsm.Model.Transcript.addScalar_openings ..)

theorem sent_proof (xs : List E) : ∀ ps : ProverState, (sent π xs ps).proof.length = ps.proof.length + 24 * xs.length := by
  induction xs with
  | nil => exact fun _ ↦ rfl
  | cons x xs ih =>
    intro ps
    have := ih (ps.addScalar π x)
    rw [ProverAsm.Model.Transcript.addScalar_proof, List.length_append, NativeProver.Transcript.length_toBytes x] at this
    rw [sent, this, List.length_cons, Nat.mul_add, Nat.add_assoc, Nat.add_comm 24]

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' m'' : MachineData}
  {own mid own' : List (BitVec 64 × Nat)} {qb qb' : List (BitVec 64)} {i : Nat} {level : Whir.Level} {before s : LevelState} {sp sp' : Sponge} {pf pf' : List UInt8} {L : List (Nat × Nat)}

/-- **`LastPiece` in a later memory.** -/
theorem LastPiece.step (hi : i ≠ 0) (h1 : 1 ≤ level.logInvRate) (h : LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ' own qb sp pf m) (hk : RecKept rt S σ T pool wp tb cell sc a m0 σ'' own' m')
    (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hc : misses L = true) (hs : OwnSame mid m.dmem m'.dmem) (hsub : ∀ b ∈ mid, b ∈ own')
    (hst : Stays own mid (levelBufs m0 m ++ openedBufs a m0 i m)) (ht : SpAt own' a.ps (levelBufs m0 m ++ (openedBufs a m0 i m ++ qb')) sp' pf' s.ps.openings m')
    (hr : ∀ r ∈ [Reg64.r12, .r14], reg m' r = reg m r) : LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ'' own' qb' sp' pf' m' := by
  have c : ∀ {o n o' n' : Nat}, (o, n) ∈ keptWords → o ≤ o' → o' + n' ≤ o + n → clear L o' n' = true := miss hc
  obtain ⟨-, n2, -⟩ := names_same (a := a) (i := i) hf hc
  have hrsp : rspOf m' = rspOf m := by
    obtain ⟨_, k1⟩ := h.base.kept
    obtain ⟨_, k2⟩ := hk
    rw [k1.rsp, k2.rsp]
  refine ⟨?_, opened_keep hf hs hsub h.opened hi (by omega) ?_ (by decide) (hst.sub fun p hp ↦ List.mem_append_right _ ?_), hf.frWord h.sizeAt (c (o := 88) (n := 8) (by decide) (by omega) (by omega)) (by decide), ?_, ?_⟩
  · rw [n2]
    exact h.base.step hf hc hk hrsp hs hsub (hst.sub fun p hp ↦ List.mem_append_left _ hp) ht
  · simp [c (o := 72) (n := 8) (o' := 72) (n' := 8) (by decide) (by omega) (by omega), c (o := 448) (n := 8) (o' := 448) (n' := 8) (by decide) (by omega) (by omega),
      c (o := 664) (n := 8) (o' := 664) (n' := 8) (by decide) (by omega) (by omega), c (o := 560) (n := 8) (o' := 560) (n' := 8) (by decide) (by omega) (by omega),
      c (o := 1680) (n := 176) (o' := 1680) (n' := 176) (by decide) (by omega) (by omega)]
  · unfold openedBufs
    rwa [ite_eq_right hi]
  · rw [hr .r12 (by simp)]; exact h.r12
  · rw [hr .r14 (by simp)]
    exact hf.frWord h.tag (c (o := 1680) (n := 176) (by decide) (by omega) (by omega)) (by decide)

/-- **After a call that adds to the proof**: from the walk to it (`m` to `m'`) and its return (`m'` to `m''`), as `grown_back` and `grind_back` state it. -/
theorem LastPiece.grown (hi : i ≠ 0) (h1 : 1 ≤ level.logInvRate) (h : LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ' own qb sp pf m) {pb : PsBufs} {v : ProverAsm.Statement.TranscriptTier.VecHdr}
    (hps : ProverStateAt m.dmem a.ps sp pf s.ps.openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : ((levelBufs m0 m ++ (openedBufs a m0 i m ++ qb)) ++ pb.blocks.map (·.1)).Nodup)
    (hA : ∀ q ∈ levelBufs m0 m ++ (openedBufs a m0 i m ++ qb), ∃ n, (q, n) ∈ own) (hs1 : OwnSame own m.dmem m'.dmem) (hf1 : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hc : misses L = true)
    {lines : Nat → BitVec 64 × Nat} (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines (without own ((hdrOf pb.proof).block 1) ++ v.block 1) m'')
    (hf2 : FrSame m0 recFrame (recFrame + 8 + 8) [] m'.dmem m''.dmem) (hs2 : OwnSame (without own ((hdrOf pb.proof).block 1)) m'.dmem m''.dmem)
    (hb : (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length) (hst : ProverStateAt m''.dmem a.ps sp' pf' s.ps.openings (withProof pb v))
    (hr : ∀ r ∈ [Reg64.r12, .r14], reg m'' r = reg m r) :
    LastPiece rt S σ T pool wp tb cell sc a m0 i level before s σ'' (without own ((hdrOf pb.proof).block 1) ++ v.block 1) qb sp' pf' m'' := by
  obtain ⟨n1, n2, n3, n4⟩ := names_swap hps hbl hnd hA hk.own hk.la hb
  refine h.step hi h1 ⟨lines, hk⟩ (hf1.trans hf2) (by unfold misses at hc ⊢; rwa [List.append_nil]) ((hs1.sub fun b hb ↦ (mem_without.mp hb).1).trans hs2) (fun b hb ↦ List.mem_append_left _ hb)
    (n3.sub fun p hp ↦ ?_) ⟨_, hst, n4, n1, fun q hq ↦ let ⟨n, h⟩ := n2 q hq; ⟨n, List.mem_append_left _ h⟩⟩ hr
  rcases List.mem_append.mp hp with hp | hp
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (List.mem_append_left _ hp)

end

end

end ProverAsm.Whir.Rec.Last
