module

public import ProverAsm.Whir.Rec.Zero.FoldedJob
public import ProverAsm.Whir.Rec.Zero.Setup
public import ProverX64V3Clmul.DropGlue.Fields.Terms
public import ProverAsm.Whir.Rec.Zero.DropWalks
import all ProverAsm.Whir.Rec.Zero.DropWalks
import ProverAsm.Whir.Rec.Zero.DropKit
import ProverAsm.Whir.Rec.Zero.DropBlocks
import ProverAsm.Whir.Rec.Kit.GlueCall
import ProverAsm.Whir.Rec.Kit.OpenedZero
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Heavy

/-!
# The frees at the end of level 0's rounds (x86-64)

`drops_zero`: from the folded polynomial (directive 2065, `AtFolded`) to directive 2123 (`AtSetup`): the code frees the lanes' vector, the lanes' weights, the stack's buffer where the commitment does not hold it, the
terms, the rounds' rows and challenges. What stays is the folded polynomial, the weight, the second copy of the challenges, the commitment and the transcript.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The model's state after the rounds of level 0**, with the commitments `cs`. -/
def zeroState (a : RecArgs) (threads : Nat) (cs : List (Tree × Nat)) : LevelState where
  mu := a.laneVars
  w := a.B.terms.lift (lastRow a threads)
  p := ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads)
  rs := (lanesAfter keccakF1600 a threads 6).1.rs
  ps := (lanesAfter keccakF1600 a threads 6).2
  cs := cs

/-- The stack's block, where the commitment does not hold it. -/
def stackBlk (a : RecArgs) (d : DataMem) : List (BitVec 64 × Nat) := if wordOf d a.data 8 = 2 then [] else blkAt d a.stackVec 8

/-- The blocks that stay. -/
def zeroOwn (a : RecArgs) (m0 : MachineData) (w r12 : BitVec 64) (b688 : List (BitVec 64 × Nat)) (pb : PsBufs) : List (BitVec 64 × Nat) :=
  (w, 24 * 2 ^ a.laneVars) :: (r12, 24 * 2 ^ a.laneVars) :: (b688 ++ (a.openedBlocks m0.dmem ++ pb.blocks))

/-- What the words 448, 560 and 664 hold: the stack's `Vec`, or an empty one. -/
def MsgAt (a : RecArgs) (m0 m : MachineData) : Prop :=
  if wordOf m0.dmem a.data 8 = 2 then FrWord m0 448 (wordOf m0.dmem a.stackVec 8) m ∧ FrWord m0 664 a.stackBuf.toNat m ∧ FrWord m0 560 a.stack.length m else NoVec m0 448 664 560 m

end

public section

theorem add8 (x : BitVec 64) : BinOp.apply .add .W64 x (BitVec.ofNat 64 8) = off x 8 := by simp [BinOp.apply, low_W64, off]

/-- An element at a place. -/
theorem mem_at {α : Type} {l : List α} {x : α} (i : Nat) (h : l[i]? = some x := by rfl) : x ∈ l := List.mem_of_getElem? h

/-- The order of the frees. -/
theorem drops_perm {α : Type} [DecidableEq α] (r v w : α) (B16 b13 b15 b17 b6 Tk Stk Opn TB PB : List α) (h : Tk.Perm (Stk ++ Opn)) :
    (r :: v :: w :: ((B16 ++ (b13 ++ b15 ++ b17 ++ b6)) ++ ((Tk ++ TB) ++ PB))).Perm ([v] ++ (B16 ++ (Stk ++ (TB ++ (b13 ++ (b15 ++ (b17 ++ (w :: r :: (b6 ++ (Opn ++ PB)))))))))) := by
  refine List.perm_iff_count.mpr fun x ↦ ?_
  have := List.perm_iff_count.mp h x
  simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
  omega

section
variable [Host] {rt : Runtime} {S Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {w v : BitVec 64} {st s0 : MachineState}

/-- The stack's `Vec` at the entry. -/
theorem stack_entry (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : ∃ cap, wordOf m0.dmem a.stackVec 8 = cap ∧ wordOf m0.dmem (off a.stackVec 8) 8 = a.stackBuf.toNat ∧ wordOf m0.dmem (off a.stackVec 16) 8 = a.stack.length ∧ 0 < cap := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨cap, v0, v8, v16, v1, -⟩, -⟩, hl, h1, -⟩ := hE.pre
  have h0 : 0 < a.stack.length := by rw [hl]; exact Nat.mul_pos h1 (Nat.two_pow_pos _)
  exact ⟨cap, usize_word v0, usize_word v8, usize_word v16, by omega⟩

/-- The tag of the stack's codeword. -/
theorem tag_lt (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : wordOf m0.dmem a.data 8 < 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨-, -, -, _, _, -, -, -, -, hc⟩, -⟩, -⟩ := hE.pre
  rcases hc with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [usize_word h0] <;> decide

/-- **The taken blocks are the stack's, if the commitment does not hold it, and the commitment's.** -/
theorem taken_perm (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : (a.taken m0.dmem).Perm (stackBlk a m0.dmem ++ a.openedBlocks m0.dmem) := by
  obtain ⟨cap, c0, c8, -, hc⟩ := stack_entry hE
  have hnt := hE.takenApart
  unfold stackBlk RecArgs.openedBlocks
  by_cases h2 : wordOf m0.dmem a.data 8 = 2
  · rw [ite_eq_left h2, List.nil_append, List.filter_eq_self.mpr fun b _ ↦ decide_eq_true (.inr h2)]
  · obtain ⟨rest, hr⟩ : ∃ rest, a.taken m0.dmem = (a.stackBuf, 8 * cap) :: rest := by
      unfold RecArgs.taken
      rw [c0, List.cons_append, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]
      exact ⟨_, rfl⟩
    have hb : blkAt m0.dmem a.stackVec 8 = [(a.stackBuf, 8 * cap)] := by
      unfold blkAt
      rw [c0, ite_eq_right (by omega), c8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [ite_eq_right h2, hb, hr]
    rw [hr, List.map_cons] at hnt
    have hn := (List.nodup_cons.mp hnt).1
    rw [List.filter_cons_of_neg (by simp [h2]), List.filter_eq_self.mpr fun b hb ↦ decide_eq_true (.inl fun e ↦ hn (List.mem_map.mpr ⟨b, hb, e⟩))]
    exact List.Perm.refl _

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The stretch with the first frees**, from directive 2065 to 2103: `K` are the blocks that stay. -/
theorem drops_first (hp : Placed recCode k) (hfree : FreeSpec rt Sf) (hSf : Sf + (recFrame + 8) ≤ S) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) {K : List (BitVec 64 × Nat)} (h : AtFolded rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v st.data)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines ([(v, 40 * a.nLanes)] ++ (blkAt st.data.dmem (fr m0 1680) 24 ++ (stackBlk a m0.dmem ++ K))) st.data)
    (hpc : st.pc = Host.addrOf (k + 2065)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st' σ2, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem K recFrame σ2 lines K [(448, 456), (560, 568), (664, 672)] st'.data → reg st'.data .rbp = reg st.data .rbp → reg st'.data .r12 = reg st.data .r12 →
      reg st'.data .r14 = BitVec.ofNat 64 a.nLanes → reg st'.data .r15 = BitVec.ofNat 64 64 → MsgAt a m0 st'.data → st'.pc = Host.addrOf (k + 2103) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS8 : recFrame + 8 ≤ S := by omega
  have hnd := own_nodup hk.own hk.la
  obtain ⟨-, n2, -⟩ := List.nodup_append.mp hnd
  obtain ⟨-, n3, -⟩ := List.nodup_append.mp n2
  have tl : ∀ {B D : List (BitVec 64 × Nat)}, (B ++ D).Nodup → ∀ b ∈ D, b ∈ B ++ D ∧ b ∉ B := fun hn b hb ↦ ⟨List.mem_append_right _ hb, fun hx ↦ (List.nodup_append.mp hn).2.2 b hx b hb rfl⟩
  obtain ⟨-, -, -, h1, h64⟩ := stack_now hE h.base
  obtain ⟨v0, v1, -⟩ := frWords3 h.vec.1
  have hb1 : blkAt st.data.dmem (fr m0 960) 40 = [(v, 40 * a.nLanes)] := by
    unfold blkAt
    rw [v0.2, ite_eq_right (by omega), ← fr_off, v1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hKs : ∀ b ∈ K, b ∈ stackBlk a m0.dmem ++ K := fun b hb ↦ List.mem_append_right _ hb
  have hKm : ∀ b ∈ K, b ∈ blkAt st.data.dmem (fr m0 1680) 24 ++ (stackBlk a m0.dmem ++ K) := fun b hb ↦ List.mem_append_right _ (hKs b hb)
  have htl64 : wordOf m0.dmem a.data 8 < 2 ^ 64 := wordOf_lt _ _
  obtain ⟨cap, c0, c8, c16, hcap⟩ := stack_entry hE
  have hc64 : cap < 2 ^ 64 := c0 ▸ wordOf_lt _ _
  have hl64 : a.stack.length < 2 ^ 64 := c16 ▸ wordOf_lt _ _
  -- The words of the stack's `Vec` in the frame.
  have t0 : FrWord m0 1168 cap st.data := by
    obtain ⟨⟨capX, x0, -⟩, -⟩ := hE.pre.2.2.2.2.2.2.2.2.2.2.1
    have ec : capX = cap := (usize_word x0).symm.trans c0
    exact ec ▸ ProverAsm.Bus.X64.wordAt_of_usizeAt ((h.lanes.stack.mono (k := 8) (by decide)).usize x0)
  have t8 : FrWord m0 1176 a.stackBuf.toNat st.data := by
    obtain ⟨⟨capX, -, x8, -⟩, -⟩ := hE.pre.2.2.2.2.2.2.2.2.2.2.1
    have := (h.lanes.stack.sub (o := 8) (k := 8) (by decide)).usize x8
    rw [← fr_off] at this
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt this
  have t16 : FrWord m0 1184 a.stack.length st.data := by
    obtain ⟨⟨capX, -, -, x16, -⟩, -⟩ := hE.pre.2.2.2.2.2.2.2.2.2.2.1
    have := (h.lanes.stack.sub (o := 16) (k := 8) (by decide)).usize x16
    rw [← fr_off] at this
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt this
  -- The lanes' vector.
  refine free_optZ hp hfree H hAr hSf (x := (2065, 960, 968, 2069)) (by simp [freesZ]) ((Mid.start hk).less (own2 := K) fun b hb ↦ List.mem_append_right _ (hKm b hb)) 40 (fun b hb ↦ by rw [hb1] at hb; exact List.mem_append_left _ hb)
    (D := blkAt st.data.dmem (fr m0 1680) 24 ++ (stackBlk a m0.dmem ++ K)) (by rw [hb1]; exact tl hnd) n2 hKm hpc hr fun s1 σ1 M1 _ p1 k1 r1 ↦ ?_
  have q1 : reg s1.data .rbx = BitVec.ofNat 64 (wordOf m0.dmem a.data 8) := by
    rw [k1 .rbx (by simp [keptV])]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl64]; exact h.rbx)
  have wd : ∀ {o x : Nat}, FrWord m0 o x st.data → o + 8 ≤ frN → FrWord m0 o x s1.data := fun hw ho ↦ M1.word hw rfl ho
  have e16 : blkAt s1.data.dmem (fr m0 1680) 24 = blkAt st.data.dmem (fr m0 1680) 24 := frBlk_same M1.frame rfl (by decide)
  have htag : ∀ {c : Bool}, (!CmpOp.apply .eq .W32 (BitVec.ofNat 64 (wordOf m0.dmem a.data 8)) (BitVec.ofNat 64 2)) = c → (wordOf m0.dmem a.data 8 = 2 ↔ c = false) := fun hc ↦ by
    have h3 : wordOf m0.dmem a.data 8 < 3 := tag_lt hE
    subst hc
    generalize wordOf m0.dmem a.data 8 = t at h3 ⊢
    interval_cases t <;> decide
  let vs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 (wordOf m0.dmem a.data 8), BitVec.ofNat 64 a.nLanes, BitVec.ofNat 64 64, BitVec.ofNat 64 cap, a.stackBuf, BitVec.ofNat 64 a.stack.length]
  let g := gv s1.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) vs
  have hA : WideAt m0 recFrame [] atTagZ g := rfl
  have n64 : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun hn ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have w368 : FrWord m0 368 a.nLanes s1.data := wd (h.base.words (368, a.nLanes) (by unfold zeroWords1; exact List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)
  have w736 : FrWord m0 736 64 s1.data := wd (h.base.words (736, 64) (by simp [zeroWords1])) (by decide)
  refine seg_walk H hS8 hp M1.kept wTagZ hA ProverAsm.Whir.Rec.OpenFirst.extra_nil p1 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ r1 ⟨fun s2 hl r2 ↦ ?_, fun s2 hl r2 ↦ ?_, trivial⟩
  · simp only [atTagZ, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr q1)
  · simp only [atTagZ, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 368 (BitVec.ofNat 64 a.nLanes).toNat s1.data; rw [n64 (by omega)]; exact w368⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, w736⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 1168 (BitVec.ofNat 64 cap).toNat s1.data; rw [n64 hc64]; exact wd t0 (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, wd t8 (by decide)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, by show FrWord m0 1184 (BitVec.ofNat 64 a.stack.length).toNat s1.data; rw [n64 hl64]; exact wd t16 (by decide)⟩⟩
  · -- The commitment does not hold the stack.
    have hne : wordOf m0.dmem a.data 8 ≠ 2 := fun hx ↦ absurd ((htag hl.2.1.1).mp hx) (by decide)
    obtain ⟨M2, -, g2, -⟩ := seg_leaf H hAr hS8 M1.kept hA ProverAsm.Whir.Rec.OpenFirst.extra_nil M1.sub hl (f' := recFrame) (o := 8) (lim := []) rfl (by omega) (by decide +kernel) fun p hp' ↦ absurd hp' List.not_mem_nil
    have M2 := M1.trans_keep M2
    have e2 : blkAt s2.data.dmem (fr m0 1680) 24 = blkAt st.data.dmem (fr m0 1680) 24 := frBlk_same M2.frame rfl (by decide)
    have b14 : reg s2.data .r14 = BitVec.ofNat 64 a.nLanes := g2 .r14 rfl
    have b15 : reg s2.data .r15 = BitVec.ofNat 64 64 := g2 .r15 rfl
    have b5 : reg s2.data .rbp = reg st.data .rbp := (g2 .rbp rfl).trans (k1 .rbp (by simp [keptV]))
    have b12 : reg s2.data .r12 = reg st.data .r12 := (g2 .r12 rfl).trans (k1 .r12 (by simp [keptV]))
    refine free_optZ hp hfree H hAr hSf (x := (2088, 1680, 1688, 2092)) (by simp [freesZ]) M2 24 (fun b hb ↦ List.mem_append_left _ (e2 ▸ hb)) (D := stackBlk a m0.dmem ++ K) (by rw [e2]; exact tl n2) n3 hKs hl.2.2 r2 fun s3 σ3 M3 _ p3 k3 r3 ↦ ?_
    refine piece hp H hAr hS8 (A := atP 2092 []) (vs := []) M3 wP2092 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun w hw ↦ absurd hw List.not_mem_nil) (lim := [(0, 672, 680)]) ⟨by decide +kernel, rfl, by decide⟩ p3 r3 fun s4 M4 w4 g4 _ _ p4 r4 ↦ ?_
    have hst : stackBlk a m0.dmem = blkAt m0.dmem a.stackVec 8 := by unfold stackBlk; rw [ite_eq_right hne]
    have e4 : blkAt s4.data.dmem (fr m0 1168) 8 = stackBlk a m0.dmem := by
      rw [hst, frBlk_same M4.frame (by decide) (by decide)]
      exact blkAt_moves h.lanes.stack
    refine free_optZ hp hfree H hAr hSf (x := (2095, 1168, 1176, 2100)) (by simp [freesZ]) M4 8 (fun b hb ↦ List.mem_append_left _ (e4 ▸ hb)) (D := K) (by rw [e4]; exact tl n3) (List.nodup_append.mp n3).2.1 (fun b hb ↦ hb) p4 r4 fun s5 σ5 M5 f5 p5 k5 r5 ↦ ?_
    refine piece hp H hAr hS8 (A := atP 2100 []) (vs := []) M5 wP2100 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun w hw ↦ absurd hw List.not_mem_nil) (lim := [(0, 456, 464), (0, 568, 576)]) ⟨by decide +kernel, rfl, by decide⟩ p5 r5 fun s6 M6 w6 g6 _ f6 p6 r6 ↦ ?_
    have all : ∀ r ∈ keptV, r ≠ .rbx → reg s6.data r = reg s2.data r := fun r hr hx ↦ by
      have e6 : reg s6.data r = reg s5.data r := by
        simp only [keptV, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hx
        · exact g6 .rbp rfl
        · exact g6 .r12 rfl
        · exact g6 .r14 rfl
        · exact g6 .r15 rfl
      have e4' : reg s4.data r = reg s3.data r := by
        simp only [keptV, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hx
        · exact g4 .rbp rfl
        · exact g4 .r12 rfl
        · exact g4 .r14 rfl
        · exact g4 .r15 rfl
      exact e6.trans ((k5 r hr).trans (e4'.trans (k3 r hr)))
    refine cont s6 σ5 (M6.norm (by decide)) ((all .rbp (by simp [keptV]) (by decide)).trans b5) ((all .r12 (by simp [keptV]) (by decide)).trans b12) ((all .r14 (by simp [keptV]) (by decide)).trans b14) ((all .r15 (by simp [keptV]) (by decide)).trans b15) ?_ p6 r6
    unfold MsgAt
    rw [ite_eq_right hne]
    have z4 : FrWord m0 664 8 s4.data := w4 (o := 664) (v := .lit 8) (by decide +kernel)
    have z6 : FrWord m0 664 8 s6.data := f6.frWord (f5.frWord z4 rfl (by decide)) (by decide) (by decide)
    exact ⟨w6 (o := 448) (v := .lit 0) (by decide +kernel), z6, w6 (o := 560) (v := .lit 0) (by decide +kernel)⟩
  · have heq : wordOf m0.dmem a.data 8 = 2 := (htag hl.2.1.1).mpr rfl
    obtain ⟨M2, w2, g2, -⟩ := seg_leaf H hAr hS8 M1.kept hA ProverAsm.Whir.Rec.OpenFirst.extra_nil M1.sub hl (f' := recFrame) (o := 8) (lim := [(0, 456, 464), (0, 568, 576), (0, 672, 680)]) rfl (by omega) (by decide +kernel) fun p hp' ↦ .inl (by
      revert p; decide)
    have M2 := M1.trans_keep M2
    have e2 : blkAt s2.data.dmem (fr m0 1680) 24 = blkAt st.data.dmem (fr m0 1680) 24 := frBlk_same M2.frame (by decide) (by decide)
    have hst : stackBlk a m0.dmem = [] := by unfold stackBlk; rw [ite_eq_left heq]
    have hKn : K.Nodup := (List.nodup_append.mp n3).2.1
    refine free_optZ hp hfree H hAr hSf (x := (2080, 1680, 1688, 2084)) (by simp [freesZ]) M2 24 (fun b hb ↦ List.mem_append_left _ (e2 ▸ hb)) (D := K) (by rw [e2]; exact fun b hb ↦ tl n2 b (hKs b hb)) hKn (fun b hb ↦ hb) hl.2.2 r2 fun s3 σ3 M3 f3 p3 k3 r3 ↦ ?_
    refine piece hp H hAr hS8 (A := atP 2084 []) (vs := []) M3 wP2084 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun w hw ↦ absurd hw List.not_mem_nil) (lim := []) ⟨by decide +kernel, rfl, by decide⟩ p3 r3 fun s4 M4 _ g4 _ f4 p4 r4 ↦ ?_
    have x448 : FrWord m0 448 (BitVec.ofNat 64 cap).toNat s2.data := w2 (o := 448) (v := .var 23) (by decide +kernel)
    have x664 : FrWord m0 664 a.stackBuf.toNat s2.data := w2 (o := 664) (v := .var 24) (by decide +kernel)
    have x560 : FrWord m0 560 (BitVec.ofNat 64 a.stack.length).toNat s2.data := w2 (o := 560) (v := .var 25) (by decide +kernel)
    have mv : ∀ {o x : Nat}, FrWord m0 o x s2.data → o + 8 ≤ frN → FrWord m0 o x s4.data := fun hw ho ↦ f4.frWord (f3.frWord hw rfl ho) rfl ho
    refine cont s4 σ3 (M4.norm (by decide)) ((g4 .rbp rfl).trans ((k3 .rbp (by simp [keptV])).trans ((g2 .rbp rfl).trans (k1 .rbp (by simp [keptV]))))) ((g4 .r12 rfl).trans ((k3 .r12 (by simp [keptV])).trans ((g2 .r12 rfl).trans (k1 .r12 (by simp [keptV])))))
      ((g4 .r14 rfl).trans ((k3 .r14 (by simp [keptV])).trans (g2 .r14 rfl))) ((g4 .r15 rfl).trans ((k3 .r15 (by simp [keptV])).trans (g2 .r15 rfl))) ?_ p4 r4
    unfold MsgAt
    rw [ite_eq_left heq, c0]
    rw [n64 hc64] at x448
    rw [n64 hl64] at x560
    exact ⟨mv x448 (by decide), mv x664 (by decide), mv x560 (by decide)⟩

/-- **The stretch with the drop of the terms and the last frees**, from directive 2103 to 2123: `F` are the blocks that stay. -/
theorem drops_last (hp : Placed recCode k) (hfree : FreeSpec rt Sf) (hdrop : ProverX64V3Clmul.DropGlue.Fields.TermsDropSpecH rt (Sf + 104)) (hSf : Sf + 104 + (recFrame + 8) ≤ S) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8)
    {F : List (BitVec 64 × Nat)} {ownT : List (BitVec 64 × Nat)} (hT : TermsH ownT st.data.dmem (fr m0 1192) a.B.terms)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines
      (termsBlocks st.data.dmem (fr m0 1192) ++ (blkAt st.data.dmem (fr m0 1328) 24 ++ (blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++ F)))) st.data)
    (w544 : FrWord m0 544 a.data.toNat st.data) (hpc : st.pc = Host.addrOf (k + 2103)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st' σ2, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem F recFrame σ2 lines F [] st'.data → (∀ r ∈ keptV, r ≠ .rbx → reg st'.data r = reg st.data r) → reg st'.data .rbx = off a.data 8 → st'.pc = Host.addrOf (k + 2123) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS8 : recFrame + 8 ≤ S := by omega
  have hnd := own_nodup hk.own hk.la
  have n1 := (List.nodup_append.mp hnd).2.1
  have n2 := (List.nodup_append.mp n1).2.1
  have n3 := (List.nodup_append.mp n2).2.1
  have n4 := (List.nodup_append.mp n3).2.1
  have tl : ∀ {B D : List (BitVec 64 × Nat)}, (B ++ D).Nodup → ∀ b ∈ D, b ∈ B ++ D ∧ b ∉ B := fun hn b hb ↦ ⟨List.mem_append_right _ hb, fun hx ↦ (List.nodup_append.mp hn).2.2 b hx b hb rfl⟩
  have f3 : ∀ b ∈ F, b ∈ blkAt st.data.dmem (fr m0 1376) 24 ++ F := fun b hb ↦ List.mem_append_right _ hb
  have f2 : ∀ b ∈ F, b ∈ blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++ F) := fun b hb ↦ List.mem_append_right _ (f3 b hb)
  have f1 : ∀ b ∈ F, b ∈ blkAt st.data.dmem (fr m0 1328) 24 ++ (blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++ F)) := fun b hb ↦ List.mem_append_right _ (f2 b hb)
  -- The drop of the terms.
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] atDrop g := rfl
  refine seg_walk H hS8 hp hk wDrop hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, trivial⟩
  obtain ⟨M1, -, g1, q1⟩ := seg_leaf H hAr hS8 hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (own1 := termsBlocks st.data.dmem (fr m0 1192) ++ (blkAt st.data.dmem (fr m0 1328) 24 ++ (blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++ F))))
    (fun b hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) rfl (by omega) (by decide +kernel) fun p hp' ↦ .inl (by revert p; decide)
  have M1 := M1.norm (L' := []) (by decide)
  have mv : Moves st.data.dmem s1.data.dmem (fr m0 1192) (fr m0 1192) 136 := eqs_moves (M1.frame.fr (n := 136) rfl (by decide))
  have hT0 := termsH_held hT
  have etb : termsBlocks s1.data.dmem (fr m0 1192) = termsBlocks st.data.dmem (fr m0 1192) := termsBlocks_move hT0 mv (M1.same.sub fun b hb ↦ List.mem_append_left _ hb)
  have hT1 := hT0.move (M1.same.sub fun b hb ↦ List.mem_append_left _ hb) mv
  refine glue_mid (bl := termsBlocks st.data.dmem (fr m0 1192)) (o := 1192) hdrop H hAr hSf (M1.less (own2 := F) fun b hb ↦ List.mem_append_right _ (f1 b hb)) f1 (q1 .rdi rfl) (by decide) (terms_okAt hT1) (by rw [terms_free, etb])
    (fun r hr ↦ by obtain ⟨b, hb, hw⟩ := terms_reads hT1 hr; exact ⟨b, etb ▸ hb, hw⟩) hl.2.2.1 r1 fun s2 σ2 M2 p2 k2 r2 ↦ ?_
  have p2 : s2.pc = Host.addrOf (k + 2106) := p2.trans hl.2.2.2
  have c2 : ∀ r ∈ keptV, reg s2.data r = reg st.data r := fun r hr ↦ by
    have hs : calleeSaved r = true := (show ∀ r ∈ keptV, calleeSaved r = true by simp [keptV, calleeSaved]) r hr
    refine (k2 r hs).trans ?_
    simp only [keptV, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact g1 .rbx rfl
    · exact g1 .rbp rfl
    · exact g1 .r12 rfl
    · exact g1 .r14 rfl
    · exact g1 .r15 rfl
  have same : ∀ {m : MachineData} {own : List (BitVec 64 × Nat)} {σ3 : RtState}, Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem F recFrame σ3 lines own [] m → ∀ {o : Nat}, o + 24 ≤ frN → blkAt m.dmem (fr m0 o) 24 = blkAt st.data.dmem (fr m0 o) 24 := fun M _ ho ↦ frBlk_same M.frame rfl ho
  have e2 := same M2 (o := 1328) (by decide)
  refine free_optZ hp hfree H hAr (by omega) (x := (2106, 1328, 1336, 2110)) (by simp [freesZ]) M2 24 (fun b hb ↦ List.mem_append_left _ (e2 ▸ hb)) (D := blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++ F)) (by rw [e2]; exact tl n1) n2 f2 p2 r2 fun s3 σ3 M3 _ p3 k3 r3 ↦ ?_
  have e3 := same M3 (o := 1352) (by decide)
  refine free_optZ hp hfree H hAr (by omega) (x := (2110, 1352, 1360, 2115)) (by simp [freesZ]) M3 24 (fun b hb ↦ List.mem_append_left _ (e3 ▸ hb)) (D := blkAt st.data.dmem (fr m0 1376) 24 ++ F) (by rw [e3]; exact tl n2) n3 f3 p3 r3 fun s4 σ4 M4 _ p4 k4 r4 ↦ ?_
  refine piece hp H hAr hS8 (A := atP 2115 [fw 544 (.var 19)]) (vs := [0, a.data]) M4 wP2115 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun w hw ↦ by
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨rfl, rfl, by decide, M4.frame.frWord w544 rfl (by decide)⟩) (lim := []) ⟨by decide +kernel, rfl, by decide⟩ p4 r4 fun s5 M5 _ g5 _ _ p5 r5 ↦ ?_
  have M5 := M5.norm (L' := []) (by decide)
  have e5 := same M5 (o := 1376) (by decide)
  refine free_optZ hp hfree H hAr (by omega) (x := (2118, 1376, 1384, 2122)) (by simp [freesZ]) M5 24 (fun b hb ↦ List.mem_append_left _ (e5 ▸ hb)) (D := F) (by rw [e5]; exact tl n3) n4 (fun b hb ↦ hb) p5 r5 fun s6 σ6 M6 _ p6 k6 r6 ↦ ?_
  refine piece hp H hAr hS8 (A := atP 2122 []) (vs := []) M6 wP2122 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun w hw ↦ absurd hw List.not_mem_nil) (lim := []) ⟨by decide +kernel, rfl, by decide⟩ p6 r6 fun s7 M7 _ g7 _ _ p7 r7 ↦ ?_
  refine cont s7 σ6 (M7.norm (by decide)) (fun r hr hx ↦ ?_) ?_ p7 r7
  · have h1 := k6 r hr
    have h2 := k4 r hr
    have h3 := k3 r hr
    have h4 := c2 r hr
    simp only [keptV, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hx
    · exact (g7 .rbp rfl).trans (h1.trans ((g5 .rbp rfl).trans (h2.trans (h3.trans h4))))
    · exact (g7 .r12 rfl).trans (h1.trans ((g5 .r12 rfl).trans (h2.trans (h3.trans h4))))
    · exact (g7 .r14 rfl).trans (h1.trans ((g5 .r14 rfl).trans (h2.trans (h3.trans h4))))
    · exact (g7 .r15 rfl).trans (h1.trans ((g5 .r15 rfl).trans (h2.trans (h3.trans h4))))
  · exact (g7 .rbx rfl).trans ((k6 .rbx (by simp [keptV])).trans ((g5 .rbx rfl).trans (add8 _)))

end

section
variable [Host] {rt : Runtime} {S Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {w v : BitVec 64} {st s0 : MachineState} {level : Whir.Level} {before : LevelState} {cs : List (Tree × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The held blocks in the order of the frees.** -/
theorem drops_own {m : MachineData} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (h : FoldBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v m) :
    CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines ([(v, 40 * a.nLanes)] ++ (blkAt m.dmem (fr m0 1680) 24 ++ (stackBlk a m0.dmem ++ (termsBlocks m0.dmem (off a.basis 24) ++
      (blkAt m.dmem (fr m0 1328) 24 ++ (blkAt m.dmem (fr m0 1352) 24 ++ (blkAt m.dmem (fr m0 1376) 24 ++ zeroOwn a m0 w (reg m .r12) (blkAt m.dmem (fr m0 688) 24) pb))))))) m := by
  classical
  have hk := fold_own h rfl rfl
  have hp := drops_perm (reg m .r12, 24 * 2 ^ a.laneVars) (v, 40 * a.nLanes) (w, 24 * 2 ^ a.laneVars) (blkAt m.dmem (fr m0 1680) 24) (blkAt m.dmem (fr m0 1328) 24) (blkAt m.dmem (fr m0 1352) 24) (blkAt m.dmem (fr m0 1376) 24) (blkAt m.dmem (fr m0 688) 24)
    _ _ _ (termsBlocks m0.dmem (off a.basis 24)) pb.blocks (taken_perm hE)
  have hn := own_nodup hk.own hk.la
  exact kept_order hk (fun b hb ↦ hp.mem_iff.mpr hb) (hp.nodup_iff.mp hn)

theorem drops_words {m m2 : MachineData} {s : LevelState} (hmu : s.mu = a.laneVars) (h : AtFolded rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v m)
    (wd : ∀ {o x : Nat}, FrWord m0 o x m → clear [(448, 456), (560, 568), (664, 672)] o = true → o + 8 ≤ frN → FrWord m0 o x m2) : ∀ x ∈ setupWords a tb s, FrWord m0 x.1 x.2 m2 := by
  have z88 : FrWord m0 88 (2 ^ s.mu) m2 := hmu ▸ wd h.lifted.size (by decide) (by decide)
  have z928 : FrWord m0 928 a.levels.length m2 := wd (h.more (928, a.levels.length) (by simp [zeroWords2])) (by decide) (by decide)
  have z680 : FrWord m0 680 (rowsLog a) m2 := wd (h.more (680, (rowsLog a)) (by unfold zeroWords2 rowsLog; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by decide) (by decide)
  have z160 : FrWord m0 160 (a.nLanes - 1) m2 := wd (h.more (160, (a.nLanes - 1)) (by unfold zeroWords2; exact List.mem_cons_of_mem _ List.mem_cons_self)) (by decide) (by decide)
  have z544 : FrWord m0 544 a.data.toNat m2 := wd (h.base.words (544, a.data.toNat) (by simp [zeroWords1])) (by decide) (by decide)
  have z2072 : FrWord m0 2072 a.config.toNat m2 := wd (h.base.words (2072, a.config.toNat) (by simp [zeroWords1])) (by decide) (by decide)
  have z7824 : FrWord m0 7824 a.ps.toNat m2 := wd (h.base.words (7824, a.ps.toNat) (by simp [zeroWords1])) (by decide) (by decide)
  have z2064 : FrWord m0 2064 a.levels.length m2 := wd (h.base.words (2064, a.levels.length) (by simp [zeroWords1])) (by decide) (by decide)
  have z368 : FrWord m0 368 a.nLanes m2 := wd (h.base.words (368, a.nLanes) (by unfold zeroWords1; exact List.mem_cons_of_mem _ List.mem_cons_self)) (by decide) (by decide)
  have z736 : FrWord m0 736 64 m2 := wd (h.base.words (736, 64) (by simp [zeroWords1])) (by decide) (by decide)
  have z536 : FrWord m0 536 ((2 ^ 63 - 1) / 24) m2 := wd (h.base.words (536, ((2 ^ 63 - 1) / 24)) (by simp [zeroWords1])) (by decide) (by decide)
  have z2080 : FrWord m0 2080 a.configBufs.folds.toNat m2 := wd (h.base.words (2080, a.configBufs.folds.toNat) (by simp [zeroWords1])) (by decide) (by decide)
  have z2648 : FrWord m0 2648 a.configBufs.rates.toNat m2 := wd (h.base.words (2648, a.configBufs.rates.toNat) (by simp [zeroWords1])) (by decide) (by decide)
  have z8 : FrWord m0 8 (tb + addrOf inTaskDtpoffLabel).toNat m2 := wd (h.more (8, (tb + addrOf inTaskDtpoffLabel).toNat) (by simp [zeroWords2])) (by decide) (by decide)
  unfold setupWords
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact z928
  · exact z680
  · exact z160
  · exact z544
  · exact z2072
  · exact z7824
  · exact z2064
  · exact z88
  · exact z368
  · exact z736
  · exact z536
  · exact z2080
  · exact z2648
  · exact z8

theorem blk_fst {d : DataMem} {x : BitVec 64} (s : Nat) : (blkAt d x s).map (·.1) = bufAt d x (off x 8) := by
  unfold blkAt bufAt
  by_cases h : wordOf d x 8 = 0
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem own_fst (x y : BitVec 64 × Nat) (A B C : List (BitVec 64 × Nat)) : (x :: y :: (A ++ (B ++ C))).map (·.1) = [x.1] ++ [y.1] ++ A.map (·.1) ++ B.map (·.1) ++ C.map (·.1) := by simp

theorem drops_bufs {m m2 : MachineData} {F : List (BitVec 64 × Nat)} (hF : F = zeroOwn a m0 w (reg m .r12) (blkAt m.dmem (fr m0 688) 24) pb) (w464 : FrWord m0 464 w.toNat m2) (q12 : reg m2 .r12 = reg m .r12)
    (e688 : blkAt m2.dmem (fr m0 688) 24 = blkAt m.dmem (fr m0 688) 24) :
    [BitVec.ofNat 64 (wordOf m2.dmem (fr m0 464) 8)] ++ [reg m2 .r12] ++ frBuf m0 688 696 m2 ++ openedBufs a m0 0 m2 ++ pb.blocks.map (·.1) = F.map (·.1) := by
  have e1 : frBuf m0 688 696 m2 = (blkAt m.dmem (fr m0 688) 24).map (·.1) := by
    rw [← e688, blk_fst, ← fr_off]
    unfold frBuf
    exact rfl
  have e2 : openedBufs a m0 0 m2 = (a.openedBlocks m0.dmem).map (·.1) := by
    unfold openedBufs
    exact ite_eq_left rfl
  have e3 : BitVec.ofNat 64 (wordOf m2.dmem (fr m0 464) 8) = w := by rw [w464.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e3, q12, e1, e2, hF]
  unfold zeroOwn
  exact (own_fst (w, 24 * 2 ^ a.laneVars) (reg m .r12, 24 * 2 ^ a.laneVars) _ _ _).symm

/-- The stack's `Vec` and the commitment at the entry. -/
theorem entry_data (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : ProverDataAt m0.dmem a.data a.dataBufs a.μ a.ρ a.stack ∧ VecKAt m0.dmem a.stackVec a.stackBuf a.stack := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -, -, -, -, -, -, -, -, hpd, -⟩ := hE.pre
  exact ⟨hpd, hsv⟩

theorem drops_opened {m2 : MachineData} {σ2 : RtState} {F : List (BitVec 64 × Nat)} {n : Nat} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hO : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ2 lines F m2)
    (hs : OwnSame (a.openedBlocks m0.dmem) m0.dmem m2.dmem) (mo : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ F) (w72 : FrWord m0 72 (wordOf m0.dmem a.data 8) m2) (hmsg : MsgAt a m0 m2) : RecOpened a m0 F 0 level before n m2 := by
  obtain ⟨hpd, hsv⟩ := entry_data hE
  refine ⟨opened_core hE (fun _ _ _ ↦ rfl) (fun hr hm hq ↦ arg_keep hE hO hr hm hq) hs mo hpd (fun _ ↦ hsv) fun b hb ↦ hb, ?_, ?_, fun h0 ↦ absurd rfl h0⟩
  · rw [ite_eq_left rfl]
    exact w72
  · unfold MsgAt at hmsg
    by_cases h2 : wordOf m0.dmem a.data 8 = 2
    · rw [ite_eq_left h2] at hmsg
      rw [ite_eq_left ⟨rfl, h2⟩]
      exact hmsg
    · rw [ite_eq_right h2] at hmsg
      rw [ite_eq_right fun hx ↦ h2 hx.2]
      exact hmsg

theorem drops_rs {m m2 : MachineData} {σ2 : RtState} {F : List (BitVec 64 × Nat)} {xs : List E} {n : Nat} (h : ∃ p, VecEAt m.dmem (fr m0 688) p xs ∧ FrWord m0 688 n m)
    (M : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem F recFrame σ2 lines F [(448, 456), (560, 568), (664, 672)] m2) (e688 : blkAt m2.dmem (fr m0 688) 24 = blkAt m.dmem (fr m0 688) 24) (m6 : ∀ b ∈ blkAt m.dmem (fr m0 688) 24, b ∈ F) :
    VecHeld F m2.dmem (fr m0 688) xs := by
  obtain ⟨p, hv, -⟩ := h
  obtain ⟨p, hv⟩ := vec_keep M ⟨p, hv⟩ (by decide) (by decide) m6
  refine ⟨p, hv, ?_⟩
  obtain ⟨⟨cap, v0, v8, -, v1, -⟩, -⟩ := hv
  by_cases h0 : cap = 0
  · exact .inl (by show 24 * xs.length = 0; omega)
  · refine .inr ⟨(p, 24 * cap), m6 _ ?_, rfl, Nat.mul_le_mul_left _ v1⟩
    rw [← e688]
    unfold blkAt
    rw [usize_word v0, ite_eq_right h0, usize_word v8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact List.mem_singleton_self _

/-- **The setup's cut, from what the frees leave.** -/
theorem drops_setup {m m2 : MachineData} {s : LevelState} (e1 : s.mu = a.laneVars) (e2 : s.w = a.B.terms.lift (lastRow a threads)) (e3 : s.p = ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads))
    (e4 : s.rs = (lanesAfter keccakF1600 a threads 6).1.rs) (e5 : s.ps = (lanesAfter keccakF1600 a threads 6).2) {σ2 : RtState} {F : List (BitVec 64 × Nat)} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hsh : TermsShape a.μ a.B.terms) (Z : ZeroSizes a threads)
    (h : AtFolded rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v m) (hF : F = zeroOwn a m0 w (reg m .r12) (blkAt m.dmem (fr m0 688) 24) pb)
    (M : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem F recFrame σ2 lines F [(448, 456), (560, 568), (664, 672)] m2) (hbp : reg m2 .rbp = BitVec.ofNat 64 (2 ^ a.laneVars)) (q12 : reg m2 .r12 = reg m .r12)
    (b14 : reg m2 .r14 = BitVec.ofNat 64 a.nLanes) (b15 : reg m2 .r15 = BitVec.ofNat 64 64) (rbx : reg m2 .rbx = off a.data 8) (hmsg : MsgAt a m0 m2) :
    AtSetup rt S σ T pool wp tb cell sc a m0 σ2 F level before s m2 := by
  have hb := h.base
  have wd : ∀ {o x : Nat}, FrWord m0 o x m → clear [(448, 456), (560, 568), (664, 672)] o = true → o + 8 ≤ frN → FrWord m0 o x m2 := fun hw hc ho ↦ M.word hw hc ho
  have hO := M.kept
  have hndF := own_nodup hO.own hO.la
  have mw : (w, 24 * 2 ^ a.laneVars) ∈ F := hF ▸ List.mem_cons_self
  have mr : (reg m .r12, 24 * 2 ^ a.laneVars) ∈ F := hF ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have m6 : ∀ b ∈ blkAt m.dmem (fr m0 688) 24, b ∈ F := fun b hb ↦ hF ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
  have mo : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ F := fun b hb ↦ hF ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hb)))
  have mp : ∀ b ∈ pb.blocks, b ∈ F := fun b hb ↦ hF ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have hlw : (a.B.terms.lift (lastRow a threads)).size = 2 ^ a.laneVars := by rw [size_lift _ _ (by rw [Z.terms.1, hsh.low]; exact Z.mu.1), Z.terms.1]
  have hps : (ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads)).size = 2 ^ a.laneVars := (ProverAsm.Model.Whir.Induce.foldLanes_spec _ _ _).1
  have hh1 : Held F w (24 * (a.B.terms.lift (lastRow a threads)).size) := .inr ⟨_, mw, rfl, by rw [hlw]⟩
  have hh2 : Held F (reg m .r12) (24 * (ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads)).size) := .inr ⟨_, mr, rfl, by rw [hps]⟩
  have w464 : FrWord m0 464 w.toNat m2 := wd h.lifted.ptr.1 (by decide) (by decide)
  have e688 : blkAt m2.dmem (fr m0 688) 24 = blkAt m.dmem (fr m0 688) 24 := frBlk_same M.frame (by decide) (by decide)
  have hbufs := drops_bufs (a := a) (pb := pb) hF w464 q12 e688
  have hbufN := map_nodup hO.own hO.la (fun b hb ↦ hb) hndF
  refine {
    kept := ⟨lines, hO⟩
    lanes := b14
    r15 := b15
    rbx := rbx
    size := e1 ▸ hbp
    words := fun x hx ↦ ?_
    poly := ⟨by rw [q12, e3]; exact (Eqs.ofOwn M.same (by rw [Array.length_toList]; exact hh2)).es h.poly, by rw [q12, e3]; exact hh2, by rw [q12]; exact h.r12⟩
    weight := e2 ▸ ⟨w, w464, (Eqs.ofOwn M.same (by rw [Array.length_toList]; exact hh1)).es h.lifted.values, hh1⟩
    rs := ?_
    transcript := e5 ▸ ⟨sp, pb, hb.holds, Eqs.proverState (Eqs.ofOwn M.held (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) M.same mp hb.state, mp, by rw [hbufs]; exact hbufN, fun q hq ↦ ?_⟩
    opened := drops_opened hE hO ((hb.same.sub fun b hb ↦ List.mem_append_left _ (List.mem_filter.mp hb).1).trans (M.same.sub mo)) mo (wd hb.tag (by decide) (by decide)) hmsg
  }
  · exact drops_words e1 h (fun hw hc ho ↦ wd hw hc ho) x hx
  · exact e4 ▸ drops_rs h.rs M e688 m6
  · have hq' : q ∈ F.map (·.1) := hbufs ▸ List.mem_append_left _ hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq'
    exact ⟨b.2, hb⟩

/-- The second half, from directive 2103. -/
theorem drops_half (hp : Placed recCode k) (hfree : FreeSpec rt Sf) (hdrop : ProverX64V3Clmul.DropGlue.Fields.TermsDropSpecH rt (Sf + 104)) (hSf : Sf + 104 + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hsh : TermsShape a.μ a.B.terms) (h : AtFolded rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v st.data)
    (hbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ a.laneVars)) {s : LevelState} (s1 : s.mu = a.laneVars) (s2 : s.w = a.B.terms.lift (lastRow a threads))
    (s3 : s.p = ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads)) (s4 : s.rs = (lanesAfter keccakF1600 a threads 6).1.rs) (s5 : s.ps = (lanesAfter keccakF1600 a threads 6).2)
    {F : List (BitVec 64 × Nat)} (hF : F = zeroOwn a m0 w (reg st.data .r12) (blkAt st.data.dmem (fr m0 688) 24) pb) {t1 : MachineState} {σ1 : RtState}
    (M1 : Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem (termsBlocks m0.dmem (off a.basis 24) ++ (blkAt st.data.dmem (fr m0 1328) 24 ++ (blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++ F)))) recFrame σ1 lines (termsBlocks m0.dmem (off a.basis 24) ++ (blkAt st.data.dmem (fr m0 1328) 24 ++ (blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++ F)))) [(448, 456), (560, 568), (664, 672)] t1.data)
    (b5 : reg t1.data .rbp = reg st.data .rbp) (b12 : reg t1.data .r12 = reg st.data .r12) (b14 : reg t1.data .r14 = BitVec.ofNat 64 a.nLanes) (b15 : reg t1.data .r15 = BitVec.ofNat 64 64) (hmsg : MsgAt a m0 t1.data)
    (p1 : t1.pc = Host.addrOf (k + 2103)) (r1 : Reaches s0 t1) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2123) ∧ (∃ σ2 own, AtSetup rt S σ T pool wp tb cell sc a m0 σ2 own level before s st'.data) ∧ Reaches s0 st') t1 := by
  have Z := zero_sizes hE threads
  have hb := h.base
  have mT : ∀ b ∈ termsBlocks m0.dmem (off a.basis 24), b ∈ termsBlocks m0.dmem (off a.basis 24) ++ (blkAt st.data.dmem (fr m0 1328) 24 ++ (blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++
      F))) := fun b hb ↦ List.mem_append_left _ hb
  have mF : ∀ b ∈ F, b ∈ termsBlocks m0.dmem (off a.basis 24) ++ (blkAt st.data.dmem (fr m0 1328) 24 ++ (blkAt st.data.dmem (fr m0 1352) 24 ++ (blkAt st.data.dmem (fr m0 1376) 24 ++
      F))) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  -- The terms now.
  have hT0 : TermsH (termsBlocks m0.dmem (off a.basis 24)) m0.dmem (off a.basis 24) a.B.terms := termsH_entry hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
  have mv : Moves m0.dmem t1.data.dmem (off a.basis 24) (fr m0 1192) 136 := fun i hi ↦ (M1.frame.fr (o := 1192) (n := 136) (by decide) (by decide) i hi).trans (h.lanes.terms i hi)
  have sT : OwnSame (termsBlocks m0.dmem (off a.basis 24)) m0.dmem t1.data.dmem := (hb.same.sub fun b hb ↦ List.mem_append_right _ hb).trans (M1.same.sub mT)
  have eT := termsBlocks_move hT0 mv sT
  have hT1 := hT0.move sT mv
  have eb : ∀ {o : Nat}, o + 24 ≤ frN → clear [(448, 456), (560, 568), (664, 672)] o 24 = true → blkAt t1.data.dmem (fr m0 o) 24 = blkAt st.data.dmem (fr m0 o) 24 := fun ho hc ↦ frBlk_same M1.frame hc ho
  have hk1 := M1.kept
  rw [← eT, ← eb (o := 1328) (by decide) (by decide), ← eb (o := 1352) (by decide) (by decide), ← eb (o := 1376) (by decide) (by decide)] at hk1
  have w544 : FrWord m0 544 a.data.toNat t1.data := M1.word (hb.words (544, _) (by simp [zeroWords1])) (by decide) (by decide)
  refine drops_last hp hfree hdrop hSf H hAr hT1 hk1 w544 p1 r1 fun t2 σ2 M2 kr rbx p2 r2 ↦ .done _ ⟨p2, ⟨σ2, F, ?_⟩, r2⟩
  have M := (M1.less mF).trans_keep M2
  have wd1 : ∀ {o x : Nat}, FrWord m0 o x t1.data → o + 8 ≤ frN → FrWord m0 o x t2.data := fun hw ho ↦ M2.word hw rfl ho
  have hm2 : MsgAt a m0 t2.data := by
    unfold MsgAt at hmsg ⊢
    by_cases h2 : wordOf m0.dmem a.data 8 = 2
    · rw [ite_eq_left h2] at hmsg ⊢
      exact ⟨wd1 hmsg.1 (by decide), wd1 hmsg.2.1 (by decide), wd1 hmsg.2.2 (by decide)⟩
    · rw [ite_eq_right h2] at hmsg ⊢
      exact ⟨wd1 hmsg.1 (by decide), wd1 hmsg.2.1 (by decide), wd1 hmsg.2.2 (by decide)⟩
  rw [List.append_nil] at M
  exact drops_setup s1 s2 s3 s4 s5 hE hsh Z h hF M ((kr .rbp (by simp [keptV]) (by decide)).trans (b5.trans hbp)) ((kr .r12 (by simp [keptV]) (by decide)).trans b12) ((kr .r14 (by simp [keptV]) (by decide)).trans b14) ((kr .r15 (by simp [keptV]) (by decide)).trans b15) rbx hm2

/-- The parts of `zeroState`. -/
theorem zeroState_parts (a : RecArgs) (threads : Nat) (cs : List (Tree × Nat)) : (zeroState a threads cs).mu = a.laneVars ∧ (zeroState a threads cs).w = a.B.terms.lift (lastRow a threads) ∧
    (zeroState a threads cs).p = ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads) ∧ (zeroState a threads cs).rs = (lanesAfter keccakF1600 a threads 6).1.rs ∧
    (zeroState a threads cs).ps = (lanesAfter keccakF1600 a threads 6).2 := by
  simp only [zeroState, and_self]

/-- **From directive 2065 to 2123.** -/
theorem drops_zero (hp : Placed recCode k) (hfree : FreeSpec rt Sf) (hdrop : ProverX64V3Clmul.DropGlue.Fields.TermsDropSpecH rt (Sf + 104)) (hSf : Sf + 104 + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms) (h : AtFolded rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v st.data) (hbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ a.laneVars))
    (hpc : st.pc = Host.addrOf (k + 2065)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2123) ∧ (∃ σ2 own, AtSetup rt S σ T pool wp tb cell sc a m0 σ2 own level before (zeroState a threads cs) st'.data) ∧ Reaches s0 st') st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hk := drops_own hE h.toFoldBase
  obtain ⟨F, hF⟩ : ∃ F, F = zeroOwn a m0 w (reg st.data .r12) (blkAt st.data.dmem (fr m0 688) 24) pb := ⟨_, rfl⟩
  rw [← hF] at hk
  obtain ⟨s1, s2, s3, s4, s5⟩ := zeroState_parts a threads cs
  obtain ⟨s, hs⟩ : ∃ s, s = zeroState a threads cs := ⟨_, rfl⟩
  rw [← hs] at s1 s2 s3 s4 s5 ⊢
  refine drops_first (w := w) (v := v) (threads := threads) (pb := pb) (sp := sp) hp hfree (by omega) H hAr hE h hk hpc hr fun t1 σ1 M1 b5 b12 b14 b15 hmsg p1 r1 ↦ drops_half hp hfree hdrop hSf hE H hAr hsh h hbp s1 s2 s3 s4 s5 hF M1 b5 b12 b14 b15 hmsg p1 r1

end

#guard_axioms drops_zero
#guard_axioms drops_first
#guard_axioms drops_last

end

end ProverAsm.Whir.Rec.Zero
