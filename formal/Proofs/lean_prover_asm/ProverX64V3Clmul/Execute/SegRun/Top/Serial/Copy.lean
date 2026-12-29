module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopBStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Fill

/-!
# `segments::run`'s serial part (x86-64): the streams' cursors copied

Loops of sixteen, four and one copy the streams' `next`s, `v`, to the block at `b` (`start_of(run).cursors`).

- `W2`, `Lp`: a template with a source window and a block's window, and its ghosts with `i` cursors copied;
- `Cp.next`, `Cp.copy`: a leaf into such a template, and what a leaf from it copies.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Trace (add_apply mul_apply)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (sub_apply64 stride40_eval regions_of wordAt8_lt)

@[expose] public section

/-- **The streams and the block of their cursors**: `N` streams at `sp`, with the cursors `v`, in a block that the call
had, and the block at `b`, taken since. -/
structure Cp [Host] {fx : Nat → Bool} (X : Px fx) (b sp : BitVec 64) (N : Nat) (v : Nat → Nat) (xb : List Region) : Prop where
  pos : 0 < N
  cap : ∃ C, N ≤ C ∧ (sp, 40 * C) ∈ X.bl ++ X.own
  src : ∀ i < N, WordAt X.d0 (sp + BitVec.ofNat 64 (40 * i + 32)) 8 (v i)
  blk : (b, 8 * N) ∈ xb

/-- **The facts of the loops**: `n` cursors copied to the block at `b`, and the cut's own ghosts. -/
abbrev CpQ (b : BitVec 64) (v : Nat → Nat) (n : Nat) (P : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64)
    (d : DataMem) : Prop :=
  Fill b v n d ∧ P g

/-- **A template with two windows**: the source, `ks` bytes at ghost `gs`, `o` below the address `x`; the block at ghost `z`,
`kd` bytes at ghost `gd`, its word ghost `y`. -/
structure W2x (B : Cut2) (gs ks gd kd o : Nat) (x : Sym) (y z : Nat) : Prop where
  rs : B.rs = baseRs ++ [(gs, ks), (gd, kd)]
  ro : B.ro = baseRo ++ [13]
  born : ∀ i < 2, 13 + i ∈ B.born
  al : B.aliases = [(x, 13, (o : Int)), (.bin .add .W64 (.var z) (.bin .mul .W64 (.var y) (.lit 8)), 14, 0)]
  bd : B.bounds = spillAligned ++ []

/-- The source's address in a ghost. -/
abbrev W2 (B : Cut2) (gs ks gd kd o x y z : Nat) : Prop := W2x B gs ks gd kd o (.var x) y z

/-- **The ghosts of such a template**, `i` cursors copied: the source at stream `i`'s cursor. -/
structure Lp (gs gd o x y z : Nat) (b sp : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop where
  blk : g z = b
  idx : g y = BitVec.ofNat 64 i
  src : g x = sp + BitVec.ofNat 64 (40 * i + 32 + o)
  w13 : g gs = sp + BitVec.ofNat 64 (40 * i + 32)
  w14 : g gd = b + BitVec.ofNat 64 (8 * i)

end

public section

variable [Host] {fx : Nat → Bool} {X : Px fx} {xb : List Region} {Q Q' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {A B : Cut2} {b sp : BitVec 64} {N i m : Nat} {v : Nat → Nat} {R : MachineState → Prop}
  {P : (Nat → BitVec 64) → Prop} {gs ks gd kd o x y z : Nat}

/-! ## Addresses -/

omit [Host] in
theorem off_add (x : BitVec 64) (a n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (x + BitVec.ofNat 64 n) = x + BitVec.ofNat 64 (n + a) := by
  rw [add_apply, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
theorem off_sub (x : BitVec 64) (a n : Nat) :
    BinOp.apply .sub .W64 (x + BitVec.ofNat 64 (n + a)) (BitVec.ofNat 64 a) = x + BitVec.ofNat 64 n := by
  rw [sub_apply64, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

omit [Host] in
/-- A source's alias in its window. -/
theorem alias_off {x y z : BitVec 64} {n a : Nat} (h : y = x + BitVec.ofNat 64 (n + a)) (h' : z = x + BitVec.ofNat 64 n) :
    y = z + BitVec.ofInt 64 a := by
  rw [h, h', show BitVec.ofInt 64 (a : Int) = BitVec.ofNat 64 a from BitVec.ofInt_natCast .., BitVec.add_assoc,
    ← BitVec.ofNat_add]

omit [Host] in
/-- Word `n` of a block. -/
theorem off_word (x : BitVec 64) (n : Nat) : BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BitVec.ofNat 64 n)
    (BitVec.ofNat 64 8)) = x + BitVec.ofNat 64 (8 * n) := by
  rw [mul_apply, add_apply, Nat.mul_comm]

omit [Host] in
/-- Stream `n`'s cursor. -/
theorem off_stream (x : BitVec 64) (a n : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BinOp.apply .add .W64 x
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BinOp.apply .mul .W64 (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))) = x + BitVec.ofNat 64 (40 * n + a) := by
  rw [stride40_eval, add_apply x, off_add]

/-! ## The blocks -/

/-- The start's sizes. -/
theorem Cp.lt (hX : X.Ok) (C : Cp X b sp N v xb) : 40 * N ≤ 2 ^ 64 := by
  obtain ⟨M, h, hm⟩ := C.cap
  have := (hX.sofar.apart.2.2 _ (hX.sofar.live_of_lv hm)).2.1
  unfold NoWrap at this
  dsimp only at this
  omega

theorem Cp.n64 (hX : X.Ok) (C : Cp X b sp N v xb) : N < 2 ^ 64 := by
  have := C.lt hX
  omega

/-- The block at `b` does not wrap. -/
theorem Cp.wrap (C : Cp X b sp N v xb) {σ : RtState} {d : DataMem}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) : NoWrap b (8 * N) :=
  (hS.sofar.apart.2.2 _ (hS.live C.blk)).2.1

/-- **A leaf into a loop**, `i` cursors copied: the windows at stream `i`'s cursor and at the block's word `i`. -/
theorem Cp.nextx (hX : X.Ok) (C : Cp X b sp N v xb) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)}
    (hA0 : A.rs = baseRs ++ ws0) {x : Sym} (hB : W2x B gs ks gd kd o x y z) {S : SState}
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + B.i))
    {σs : List (Nat × Sym)} (hσ : σFree fx σs = true) {lim limF : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B 13 S lim = true) (hcv : (A.dirty ++ limF).all (covered σs [] A B) = true) (hFr : Prep.FrLim limF)
    (hlim : ∀ q ∈ lim, q ∈ limF ∨ ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p)
    (hx : x.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) = sp + BitVec.ofNat 64 (40 * i + 32 + o))
    (hz : gOf σs (A.envAt X.c.k g st.data) z = b) (hy : gOf σs (A.envAt X.c.k g st.data) y = BitVec.ofNat 64 i)
    (hs : gOf σs (A.envAt X.c.k g st.data) gs = sp + BitVec.ofNat 64 (40 * i + 32))
    (hd : gOf σs (A.envAt X.c.k g st.data) gd = b + BitVec.ofNat 64 (8 * i))
    (hF : Fill b v i st'.data.dmem) (hP : P (gOf σs (A.envAt X.c.k g st.data)))
    (p1 : 0 < ks) (p2 : 0 < kd) (hks : 40 * i + 32 + ks ≤ 40 * N) (hkd : 8 * i + kd ≤ 8 * N) :
    X.At B xb (CpQ b v i P) (gOf σs (A.envAt X.c.k g st.data)) st' := by
  have hg' := (gSame_gOf (E := A.envAt X.c.k g st.data) hA.p.1 hσ fun _ ↦ rfl).base hX
  have hR := regions_of hg' hB.rs
  refine Px.next hX hA hA0 hB.rs hB.ro hB.born hB.bd hm hpc hσ hok hcv hFr hlim (fun σ hS _ ↦ ⟨?_, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩)
    fun _ _ _ _ ↦ ⟨hF, hP⟩
  · obtain ⟨M, hM, hsp⟩ := C.cap
    have hsp' : (sp, 40 * M) ∈ xb ++ (X.bl ++ X.own) := List.mem_append_right _ hsp
    have hb' : (b, 8 * N) ∈ xb ++ (X.bl ++ X.own) := List.mem_append_left _ C.blk
    have hne : (sp, 40 * M) ≠ (b, 8 * N) := fun e ↦ hS.new _ C.blk (e ▸ hX.sofar.live_of_lv hsp)
    have hw1 := live_win hX.layout hS.sofar hsp' p1 (x := 40 * i + 32) (by omega)
    have hw2 := live_win hX.layout hS.sofar hb' p2 (x := 8 * i) hkd
    show Wins X.c st'.data.dmem B.ro [(_, ks), (_, kd)]
    rw [hs, hd]
    exact Wins.two hw1.1 hw2.1 (fun _ ↦ hw1.2) (fun _ ↦ hw2.2) (win_apart hS.sofar (hS.sofar.live_of_lv hsp')
      (hS.sofar.live_of_lv hb') hne p1 p2 (by omega) hkd)
  · rw [hB.al] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine (alias_off hx hs).trans (congrArg (· + _) (Env.base_eq (n := ks) ?_).symm)
      show (B.regions _)[13]? = _
      rw [hR]
      rfl
    · have e : BinOp.apply .add .W64 (gOf σs (A.envAt X.c.k g st.data) z) (BinOp.apply .mul .W64
          (gOf σs (A.envAt X.c.k g st.data) y) (BitVec.ofNat 64 8)) = gOf σs (A.envAt X.c.k g st.data) gd := by
        rw [hz, hy, off_word, hd]
      refine e.trans (((Env.base_eq (n := kd) ?_).symm).trans (BitVec.add_zero _).symm)
      show (B.regions _)[14]? = _
      rw [hR]
      rfl

/-- `Cp.nextx` with the ghosts' facts as `Lp`. -/
theorem Cp.next (hX : X.Ok) (C : Cp X b sp N v xb) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)}
    (hA0 : A.rs = baseRs ++ ws0) (hB : W2 B gs ks gd kd o x y z) {S : SState}
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + B.i))
    {σs : List (Nat × Sym)} (hσ : σFree fx σs = true) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B 13 S lim = true) (hcv : (A.dirty ++ []).all (covered σs [] A B) = true)
    (hlim : ∀ q ∈ lim, ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p)
    (G : Lp gs gd o x y z b sp i (gOf σs (A.envAt X.c.k g st.data)))
    (hF : Fill b v i st'.data.dmem) (hP : P (gOf σs (A.envAt X.c.k g st.data)))
    (p1 : 0 < ks) (p2 : 0 < kd) (hks : 40 * i + 32 + ks ≤ 40 * N) (hkd : 8 * i + kd ≤ 8 * N) :
    X.At B xb (CpQ b v i P) (gOf σs (A.envAt X.c.k g st.data)) st' :=
  C.nextx hX hA hA0 hB hm hpc hσ hok hcv (fun _ hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ .inr (hlim q hq))
    G.src G.blk G.idx G.w13 G.w14 hF hP p1 p2 hks hkd

/-- **What a leaf of a loop copies**: `m` cursors more, and its writes are in the block. -/
theorem Cp.copyx (hX : X.Ok) (C : Cp X b sp N v xb) (hB : A.rs = baseRs ++ [(gs, ks), (gd, kd)])
    (hA : X.At A xb (CpQ b v i P) g st) (hs : g gs = sp + BitVec.ofNat 64 (40 * i + 32))
    (hd : g gd = b + BitVec.ofNat 64 (8 * i)) (hn : i + m ≤ N) (hkd : 8 * m ≤ kd) {T : SState}
    (hm : Match (A.envAt X.c.k g st.data) T st'.data) (hw : writesWithin T [(14, 0, 8 * m)] = true)
    (hf : ∀ j < m, ∀ x < 8, findWrite 14 (8 * j + x) T.mem = some (.load 13 (40 * j) 8, x)) :
    Fill b v (i + m) st'.data.dmem ∧
      ∀ q ∈ [(14, 0, 8 * m)], ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p := by
  obtain ⟨hgs, -, ⟨σ, hS⟩, hF, -⟩ := hA.p
  have hR := regions_of (hgs.base hX) hB
  have h14 : (A.envAt X.c.k g st.data).regions[14]? = some (b + BitVec.ofNat 64 (8 * i), kd) := by
    show (A.regions g)[14]? = _
    rw [hR, ← hd]
    rfl
  have h13 : (A.envAt X.c.k g st.data).base 13 = sp + BitVec.ofNat 64 (40 * i + 32) :=
    (Env.base_eq (n := ks) (show (A.regions g)[13]? = _ by rw [hR]; rfl)).trans hs
  have hnw := C.wrap hS
  obtain ⟨M, hM, hsp⟩ := C.cap
  refine ⟨Fill.leaf hm hF hnw hn h14 hkd (hm.sameOutside_within hA.wf hw) fun j hj ↦ ⟨_, hf j hj, ?_⟩, fun q hq p hp ↦ ?_⟩
  · have hsr := C.src (i + j) (by omega)
    have hv := hS.word hX.sofar hsr fun t ht ↦ ⟨_, hsp, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)⟩
    rw [load_of (off := 40 * j) h13 (v := v (i + j)) (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 40 * i + 32 + 40 * j = 40 * (i + j) + 32 by omega]
      exact hv), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordAt8_lt hv)]
  · obtain rfl := List.mem_singleton.mp hq
    exact ⟨_, C.blk, Fill.lim hnw hn h14 hp⟩

/-- `Cp.copyx` with the ghosts' facts as `Lp`. -/
theorem Cp.copy (hX : X.Ok) (C : Cp X b sp N v xb) (hB : W2 A gs ks gd kd o x y z)
    (hA : X.At A xb (CpQ b v i P) g st) (G : Lp gs gd o x y z b sp i g) (hn : i + m ≤ N) (hkd : 8 * m ≤ kd) {T : SState}
    (hm : Match (A.envAt X.c.k g st.data) T st'.data) (hw : writesWithin T [(14, 0, 8 * m)] = true)
    (hf : ∀ j < m, ∀ x < 8, findWrite 14 (8 * j + x) T.mem = some (.load 13 (40 * j) 8, x)) :
    Fill b v (i + m) st'.data.dmem ∧
      ∀ q ∈ [(14, 0, 8 * m)], ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p :=
  C.copyx hX hB.rs hA G.w13 G.w14 hn hkd hm hw hf

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
