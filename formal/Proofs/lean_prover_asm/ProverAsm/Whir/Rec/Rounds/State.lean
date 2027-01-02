module

public import ProverAsm.Whir.Rec.Rounds.Model
public import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Whir.Rec.OpenLater.Pre
import NativeProver.Transcript.Bytes
import ProverAsm.Commit.X64.LeafHash.Basic
import ProverAsm.Heavy

/-!
# The rounds of a level: the state between two calls

- `wroteR`: the ranges of the frame that the rounds write.
- `RoundBase`: what each point of a round has: the cut's `CallKept` with the held blocks listed, the frame and the blocks `mid` as at the level's start, the transcript, and the challenges so far.
- `Tabs`: the folded polynomial and the weight. `RoundAt`: the start of a round.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.OpenLater
open ProverAsm.Model.Whir.Recursive (LevelState msgSum)
open ProverAsm.Model.Transcript (Holds ProverState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the rounds write. -/
def wroteR : List (Nat × Nat) :=
  [(16, 24), (136, 160), (184, 192), (288, 312), (400, 424), (464, 472), (496, 520), (752, 776), (960, 968), (992, 1000), (1168, 1216), (1504, 1528), (3136, 3232)]

/-- The ranges `L` are among the ranges `L'`. -/
def within (L L' : List (Nat × Nat)) : Bool := L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2

section
variable [Kraken.Labels]

/-- **A point of a round**, RSP `f` bytes below the entry's. `P`: the blocks of the tables; `rb`: the challenges' buffer; `mid`: the blocks that the rounds do not touch; `mA`: the state at the level's start;
`c`: the number of rounds begun, in R12. -/
structure RoundBase (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (mid : List (BitVec 64 × Nat)) (rb : BitVec 64) (f : Nat)
    (P : List (BitVec 64 × Nat)) (ps : ProverState) (c : Nat) (rs : List E) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (pb : PsBufs) (sp : Sponge) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines (P ++ (rb, 96) :: (mid ++ pb.blocks)) m
  frame : FrSame m0 recFrame (recFrame + 8 + 8) wroteR mA.dmem m.dmem
  os : OwnSame mid mA.dmem m.dmem
  holds : Holds ps.fs sp
  state : ProverStateAt m.dmem a.ps sp ps.proof ps.openings pb
  rs : VecEAt m.dmem (fr m0 136) rb rs ∧ UsizeAt m.dmem (fr m0 136) 4
  neg : FrWord m0 16 (2 ^ 64 - 4) m
  r12 : reg m .r12 = BitVec.ofNat 64 c
  r15 : reg m .r15 = 4#64

/-- **The folded polynomial** `p` in its `Vec` and **the weight** `w`, each of `n` scalars, at `pp` and `pw`. -/
structure Tabs (m0 : MachineData) (n : Nat) (pp pw : BitVec 64) (p w : Array E) (m : MachineData) : Prop where
  poly : VecEAt m.dmem (fr m0 496) pp p.toList
  weight : EsAt m.dmem pw w.toList
  wp : FrWord m0 464 pw.toNat m
  wc : ∃ c : BitVec 64, c ≠ 0 ∧ FrWord m0 184 c.toNat m
  sizes : p.size = n ∧ w.size = n

/-- A round's message in the frame at `o`. -/
def MsgAt (m0 : MachineData) (o : Nat) (s : LevelState) (m : MachineData) : Prop := EsAt m.dmem (fr m0 o) [(msgSum s.p s.w).u0, (msgSum s.p s.w).u2]

/-- **The state at the start of round `j`** of a level that began in `before`, and after the last round (`j = 4`). -/
def RoundAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (mid : List (BitVec 64 × Nat)) (rb : BitVec 64)
    (before : LevelState) (j : Nat) (m : MachineData) : Prop :=
  ∃ σ' lines pb sp pp pw np nw, let s := roundIter keccakF1600 before j; let n := 2 ^ (before.mu - j)
    (24 * n ≤ np ∧ 24 * n ≤ nw) ∧ RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb recFrame [(pp, np), (pw, nw)] s.ps (j + 1) s.rs σ' lines pb sp m ∧ Tabs m0 n pp pw s.p s.w m ∧ (j < 4 → MsgAt m0 1168 s m) ∧
      reg m .r13 = fr m0 3136 ∧ reg m .rbp = fr m0 3184 ∧ (reg m .r14).toNat = n

end

/-- The values of a template's variables: the frame's base, then `vs` from variable 18. -/
def gh (b : BitVec 64) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then b else vs.getD (j - 18) 0

end

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 mA m m' : MachineData} {lines lines'' : Nat → BitVec 64 × Nat} {mid P P' own own' : List (BitVec 64 × Nat)} {rb : BitVec 64} {f f' c : Nat} {ps ps' : ProverState} {rs : List E} {pb : PsBufs} {sp : Sponge}
  {blocks : List (BitVec 64 × Nat)} {p0 : BitVec 64}

/-- A cut may forget held blocks, or list them in another order. -/
theorem kept_sub (h : CallKept rt S σ T pool wp tb cell sc f blocks p0 m0 σ' lines own m) (hs : ∀ b ∈ own', b ∈ own) (hn : own'.Nodup) : CallKept rt S σ T pool wp tb cell sc f blocks p0 m0 σ' lines own' m where
  rsp := h.rsp
  df := h.df
  saved := h.saved
  ret := h.ret
  run := h.run
  inTask := h.inTask
  mem := h.mem
  old b hb := h.old b (hs b hb)
  offLines b hb := h.offLines b (hs b hb)
  own := ⟨fun b hb ↦ h.own.live b (hs b hb), List.Pairwise.imp_of_mem (fun h1 h2 hne ↦ own_apart h.own (hs _ h1) (hs _ h2) hne) hn, fun b hb ↦ h.own.stack b (hs b hb)⟩

/-- **A step that leaves what the base has.** -/
theorem RoundBase.move (h : RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb f P ps c rs σ' lines pb sp m)
    (hk : CallKept rt S σ T pool wp tb cell sc f' (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines'' (P' ++ (rb, 96) :: (mid ++ pb.blocks)) m') {L : List (Nat × Nat)}
    (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hL : (within L wroteR && clear L 136 24 && clear L 16) = true) (hs : OwnSame ((a.ps, proverStateBytes) :: own) m.dmem m'.dmem)
    (ho : ∀ b ∈ (rb, 96) :: (mid ++ pb.blocks), b ∈ own) (h12 : reg m' .r12 = reg m .r12) (h15 : reg m' .r15 = reg m .r15) (hrs : rs.length ≤ 4) :
    RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb f' P' ps c rs σ'' lines'' pb sp m' := by
  simp only [Bool.and_eq_true] at hL
  have hs' : OwnSame own m.dmem m'.dmem := hs.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have e136 := hf.fr (o := 136) (n := 24) hL.1.2 (by decide)
  refine ⟨hk, ?_, h.os.trans (hs'.sub fun b hb ↦ ho b (by simp [hb])), h.holds, ?_, ⟨⟨e136.vec h.rs.1.1, ?_⟩, (e136.mono (by decide)).usize h.rs.2⟩, hf.frWord h.neg hL.2 (by decide), h12.trans h.r12, h15.trans h.r15⟩
  · have hm : FrSame m0 recFrame (recFrame + 8 + 8) wroteR m.dmem m'.dmem := hf.mono hL.1.1
    exact (h.frame.trans hm).mono (by decide)
  · refine Eqs.proverState (own := own) (Eqs.ofOwn hs (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hs' (fun x hx ↦ ho x (by simp [hx])) h.state
  · exact (Eqs.ofOwn hs' (.inr ⟨(rb, 96), ho _ List.mem_cons_self, rfl, by omega⟩)).es h.rs.1.2

/-- **A step that leaves the tables.** -/
theorem Tabs.move {n : Nat} {pp pw : BitVec 64} {p w : Array E} (h : Tabs m0 n pp pw p w m) {L : List (Nat × Nat)} (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem)
    (hL : (clear L 496 24 && clear L 464 && clear L 184) = true) (hs : OwnSame own m.dmem m'.dmem) {np nw : Nat} (hn : 24 * n ≤ np ∧ 24 * n ≤ nw) (hp : (pp, np) ∈ own) (hw : (pw, nw) ∈ own) : Tabs m0 n pp pw p w m' := by
  simp only [Bool.and_eq_true] at hL
  obtain ⟨c, h0, h1⟩ := h.wc
  refine ⟨⟨(hf.fr (o := 496) (n := 24) hL.1.1 (by decide)).vec h.poly.1, (Eqs.ofOwn hs (.inr ⟨_, hp, rfl, by rw [Array.length_toList, h.sizes.1]; exact hn.1⟩)).es h.poly.2⟩,
    (Eqs.ofOwn hs (.inr ⟨_, hw, rfl, by rw [Array.length_toList, h.sizes.2]; exact hn.2⟩)).es h.weight, hf.frWord h.wp hL.1.2 (by decide), ⟨c, h0, hf.frWord h1 hL.2 (by decide)⟩, h.sizes⟩

theorem toNat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem word_us {d : DataMem} {x : BitVec 64} {n : Nat} (h : UsizeAt d x n) : WordAt d x 8 (BitVec.ofNat 64 n).toNat := by rw [toNat64 h.1]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt h

/-- The three words of a `Vec` in the frame. -/
theorem vec_words {d : DataMem} {o len : Nat} {p : BitVec 64} (h : VecAt d (fr m0 o) p len) : ∃ cap, cap < 2 ^ 63 ∧ len ≤ cap ∧ p ≠ 0 ∧ p.toNat % 8 = 0 ∧ UsizeAt d (fr m0 o) cap ∧
    WordAt d (fr m0 o) 8 (BitVec.ofNat 64 cap).toNat ∧ WordAt d (fr m0 (o + 8)) 8 p.toNat ∧ WordAt d (fr m0 (o + 16)) 8 (BitVec.ofNat 64 len).toNat := by
  obtain ⟨cap, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨cap, h5, h4, h6, h7, h1, word_us h1, by rw [fr_off]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt h2, by rw [fr_off]; exact word_us h3⟩

/-- A `Vec` from its three words. -/
theorem vec_of {d : DataMem} {o cap len : Nat} {p : BitVec 64} (h1 : WordAt d (fr m0 o) 8 (BitVec.ofNat 64 cap).toNat) (h2 : WordAt d (fr m0 (o + 8)) 8 p.toNat) (h3 : WordAt d (fr m0 (o + 16)) 8 (BitVec.ofNat 64 len).toNat)
    (hc : cap < 2 ^ 63) (hl : len ≤ cap) (h0 : p ≠ 0) (h8 : p.toNat % 8 = 0) : VecAt d (fr m0 o) p len := by
  rw [toNat64 (by omega)] at h1 h3
  rw [fr_off] at h2 h3
  exact ⟨cap, ProverAsm.Bus.X64.usizeAt_of_wordAt h1 (by omega), ProverAsm.Bus.X64.usizeAt_of_wordAt h2 (BitVec.isLt _), ProverAsm.Bus.X64.usizeAt_of_wordAt h3 (by omega), hl, hc, h0, h8⟩

/-- The three words of a scalar. -/
theorem e_words (m0 : MachineData) {d : DataMem} {x : BitVec 64} {e : E} (h : BytesAt d x e.toBytes) : ∃ w0 w1 w2 : BitVec 64, WordAt d x 8 w0.toNat ∧ WordAt d (off x 8) 8 w1.toNat ∧ WordAt d (off x 16) 8 w2.toNat ∧
    ∀ d' y, WordAt d' y 8 w0.toNat → WordAt d' (off y 8) 8 w1.toNat → WordAt d' (off y 16) 8 w2.toNat → BytesAt d' y e.toBytes := by
  have hm : ∀ i < 24, (d.get? (x + BitVec.ofNat 64 i)) = some ((e.toBytes)[i]?.getD 0) := fun i hi ↦ by
    have := h i (by rw [NativeProver.Transcript.length_toBytes]; exact hi)
    rw [this, List.getElem?_eq_getElem (by rw [NativeProver.Transcript.length_toBytes]; exact hi)]
    rfl
  have hw : ∀ o, o + 8 ≤ 24 → WordAt d (off x o) 8 (BitVec.ofNat 64 (wordOf d (off x o) 8)).toNat := fun o ho ↦ by
    rw [toNat64 (ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (by decide))]
    refine ⟨fun i hi ↦ ?_, rfl⟩
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm _ (by omega)]
    rfl
  have o0 : ∀ z : BitVec 64, off z 0 = z := fun z ↦ BitVec.add_zero z
  have h00 := hw 0 (by decide)
  rw [show WordAt d (off x 0) 8 _ = WordAt d x 8 _ from by rw [o0]] at h00
  refine ⟨_, _, _, h00, hw 8 (by decide), hw 16 (by decide), fun d' y h0 h1 h2 i hi ↦ ?_⟩
  rw [← h i hi]
  rw [NativeProver.Transcript.length_toBytes] at hi
  have hi : i < 24 := hi
  have key : ∀ o j, i = o + j → j < 8 → o + 8 ≤ 24 → WordAt d' (off y o) 8 (BitVec.ofNat 64 (wordOf d (off x o) 8)).toNat → d'.get? (y + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i) := fun o j e hj ho hx ↦ by
    have e1 := known_word (d := { m0 with dmem := d' }) hx hj
    have e2 := known_word (d := { m0 with dmem := d }) (hw o ho) hj
    rw [e, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact e1.trans e2.symm
  by_cases h8 : i < 8
  · exact key 0 i (by omega) h8 (by decide) (by rw [o0 y, o0 x]; exact h0)
  · by_cases h16 : i < 16
    · exact key 8 (i - 8) (by omega) (by omega) (by decide) h1
    · exact key 16 (i - 16) (by omega) (by omega) (by decide) h2

end

section
variable [Host] {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {m0 : MachineData} {F : Nat} {es : List (BitVec 64 × Nat)}

public theorem wide_w (hA : WideAt m0 F es A g) {d : MachineData} {o : Nat} {s : NativeRustcX64.Sym} (h : WordAt d.dmem (slot m0 F o) 8 (s.eval (A.envAt k g d)).toNat) :
    (fw o s).n = 8 ∧ WordAt d.dmem ((A.envAt k g d).base (fw o s).r + BitVec.ofNat 64 (fw o s).off) 8 ((fw o s).v.eval (A.envAt k g d)).toNat :=
  ⟨rfl, by
    show WordAt _ ((A.envAt k g d).base 0 + BitVec.ofNat 64 (o + 8)) 8 _
    rw [wide_base hA, base_slot]
    exact h⟩

public theorem cond_zero {env : Env} {x : NativeRustcX64.Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval env = true) : x.eval env = 0 := by
  simpa [SBool.eval, CmpOp.apply, NativeRustcX64.Sym.eval, low, Width.bits] using h

public theorem cond_ne {env : Env} {x : NativeRustcX64.Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval env = false) : x.eval env ≠ 0 := by
  simpa [SBool.eval, CmpOp.apply, NativeRustcX64.Sym.eval, low, Width.bits] using h

end

end ProverAsm.Whir.Rec.Rounds
