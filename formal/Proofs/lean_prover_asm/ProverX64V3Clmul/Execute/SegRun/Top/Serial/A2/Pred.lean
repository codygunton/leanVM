module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.CursorVal
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopAWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.CopyLoops
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): `p.start(k).cursors`

The loops of eight (1299) and of one (1328) store `at2.cursors[i] + dcur[i] (k - 2)`, `i < m`, to the block at `b`,
until 1339. `W3`, `L3`: a template with three windows and its ghosts; `Pd.next`, `Pd.store`: a leaf into such a template,
and what a leaf from it stores; `bo_walk`, `bv_walk`: the loops.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Trace (add_apply add_ofNat_apply)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)
open ProverX64V3Clmul.Execute.SegRun (lane_mul sub2_val cur_val)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (regions_of wordAt8_lt lo32)

@[expose] public section

/-- **The predicted cursors' block**: `m` entries at `b`, taken since; `at2.cursors` at `pa` and `dcur` at `pd` in blocks
that the call had, with the entries `cu` and `dc`; the iteration `k`. -/
structure Pd [Host] (X : Px a2Fx) (b pa pd : BitVec 64) (m k : Nat) (cu dc : Nat → Nat) (xb : List Region) : Prop where
  pos : 0 < m
  lt : m < 2 ^ 60
  k2 : 2 ≤ k
  capA : ∃ C, m ≤ C ∧ (pa, 8 * C) ∈ X.bl ++ X.own
  capD : ∃ C, m ≤ C ∧ (pd, 8 * C) ∈ X.bl ++ X.own
  cur : ∀ i < m, WordAt X.d0 (pa + BitVec.ofNat 64 (8 * i)) 8 (cu i)
  dcur : ∀ i < m, WordAt X.d0 (pd + BitVec.ofNat 64 (8 * i)) 8 (dc i)
  blk : (b, 8 * m) ∈ xb
  gA : X.g0 208 = pa
  gD : X.g0 212 = pd
  gk : X.g0 220 = BitVec.ofNat 64 k

/-- `p.start(k)`'s cursor `i`. -/
def pv (k : Nat) (cu dc : Nat → Nat) (i : Nat) : Nat := (cu i + (k - 2) * dc i) % 2 ^ 64

/-- **What stays in the loops**: `start_of`'s block (227) and its frame and `next_free` (317), the count `m` (316) and
the block `b` (243). -/
structure PdK (b b1 w : BitVec 64) (N m : Nat) (v : Nat → Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  blk : g 243 = b
  fst : g 227 = b1
  start : g 317 = w
  cnt : g 316 = BitVec.ofNat 64 m
  fill : Fill b1 v N d

/-- **The facts of the loops**, `i` cursors stored. -/
abbrev PdQ (b b1 w : BitVec 64) (N m : Nat) (v pw : Nat → Nat) (i : Nat) (P : (Nat → BitVec 64) → Prop)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Fill b pw i d ∧ PdK b b1 w N m v g d ∧ P g

/-- **A template with the loops' three windows**, `s` bytes each, `x` their offset. -/
structure W3 (B : Cut2) (g1 g2 g3 s : Nat) (x : Sym) : Prop where
  rs : B.rs = baseRs ++ [(g1, s), (g2, s), (g3, s)]
  ro : B.ro = baseRo ++ [13, 14]
  born : ∀ i < 3, 13 + i ∈ B.born
  al : B.aliases = [(.bin .add .W64 (.var 208) x, 13, 0), (.bin .add .W64 (.var 212) x, 14, 0),
    (.bin .add .W64 (.var 243) x, 15, 0)]
  bd : B.bounds = spillAligned ++ a2Aligned

/-- The windows' ghosts, `i` cursors stored. -/
structure L3 (g1 g2 g3 : Nat) (b pa pd : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop where
  w13 : g g1 = pa + BitVec.ofNat 64 (8 * i)
  w14 : g g2 = pd + BitVec.ofNat 64 (8 * i)
  w15 : g g3 = b + BitVec.ofNat 64 (8 * i)

/-- The facts at 1299 and at 1328. -/
abbrev BvP (b pa pd : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 244 = BitVec.ofNat 64 (8 * i) ∧ L3 245 246 247 b pa pd i g
abbrev BoP (b pa pd : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g 248 = BitVec.ofNat 64 i ∧ L3 249 250 251 b pa pd i g

end

public section

theorem bv_w3 : W3 bv 245 246 247 64 (.var 244) := ⟨rfl, rfl, by decide, rfl, rfl⟩

theorem bo_w3 : W3 bo 249 250 251 8 (.bin .mul .W64 (.var 248) (.lit 8)) := ⟨rfl, rfl, by decide, rfl, rfl⟩

/-- The loops' ghosts are the cuts' own. -/
theorem free_pred : (σFree a2Fx σBm1 = true ∧ σFree a2Fx σBm2 = true) ∧ (σFree a2Fx σBv0 = true ∧ σFree a2Fx σBv2 = true) ∧
    σFree a2Fx σBo0 = true ∧ σFree a2Fx [] = true := by
  decide +kernel

theorem free_bj : σFree a2Fx σBj1 = true ∧ σFree a2Fx σBj2 = true ∧
    exFree a2Fx (exOf [(Reg64.rax, 243)] []) = true := by
  decide +kernel

/-! ## The stores' values -/

section
variable [Host]

theorem laneK_eval (E : Env) (o : Nat) :
    (laneK o).eval E = E.load 13 o 8 + E.load 14 o 8 * (E.vars 220 + 18446744073709551614#64) := by
  have h32 : (BitVec.toNat (low Width.W8 32#64) &&& shiftMask Width.W64) = 32 := by decide
  simp only [laneK, lo32, k2S, k2hi, Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount, h32]
  have hs : ∀ x : BitVec 64, x.ushiftRight 32 = x >>> 32 := fun _ ↦ rfl
  simp only [hs]
  rw [lane_mul, BitVec.add_comm]

theorem oneK_eval (E : Env) :
    oneK.eval E = E.load 13 0 8 + E.load 14 0 8 * (E.vars 220 + 18446744073709551614#64) := by
  simp only [oneK, k2S, Sym.eval, BinOp.apply, low_W64, ext_W64]

end

variable [Host] {X : Px a2Fx} {xb : List Region} {Q : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState} {A B : Cut2} {b b1 w pa pd : BitVec 64} {N m k i n : Nat} {v cu dc : Nat → Nat}
  {R : MachineState → Prop} {P : (Nat → BitVec 64) → Prop} {g1 g2 g3 s : Nat} {x : Sym}

omit [Host] in
/-- An entry's offset. -/
theorem mul8_of {y : BitVec 64} (h : y = BitVec.ofNat 64 i) :
    BinOp.apply .mul .W64 y (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * i) := by
  rw [h, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]

/-- The block at `b` does not wrap. -/
theorem Pd.wrap (C : Pd X b pa pd m k cu dc xb) {σ : RtState} {d : DataMem}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 xb σ d) : NoWrap b (8 * m) :=
  (hS.sofar.apart.2.2 _ (hS.live C.blk)).2.1

/-- **A leaf into a loop**, `i` cursors stored. -/
theorem Pd.next (hX : X.Ok) (C : Pd X b pa pd m k cu dc xb) (hA : X.At A xb Q g st) {ws0 : List (Nat × Nat)}
    (hA0 : A.rs = baseRs ++ ws0) (hB : W3 B g1 g2 g3 s x) {S : SState}
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + B.i))
    {σs : List (Nat × Sym)} (hσ : σFree a2Fx σs = true) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B 13 S lim = true) (hcv : (A.dirty ++ []).all (covered σs [] A B) = true)
    (hlim : ∀ q ∈ lim, ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p)
    (G : L3 g1 g2 g3 b pa pd i (gOf σs (A.envAt X.c.k g st.data)))
    (hx : x.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) = BitVec.ofNat 64 (8 * i))
    (hF : Fill b (pv k cu dc) i st'.data.dmem)
    (hK : PdK b b1 w N m v (gOf σs (A.envAt X.c.k g st.data)) st'.data.dmem) (hP : P (gOf σs (A.envAt X.c.k g st.data)))
    (hs : 0 < s) (hi : 8 * i + s ≤ 8 * m) :
    X.At B xb (PdQ b b1 w N m v (pv k cu dc) i P) (gOf σs (A.envAt X.c.k g st.data)) st' := by
  have hgs' := gSame_gOf (E := A.envAt X.c.k g st.data) hA.p.1 hσ fun _ ↦ rfl
  have hR := regions_of (hgs'.base hX) hB.rs
  refine Px.next hX hA hA0 hB.rs hB.ro hB.born hB.bd hm hpc hσ hok hcv (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ .inr (hlim q hq)) (fun σ hS _ ↦ ⟨?_, fun q hq ↦ ?_, fun q hq ↦ .inl (a2Aligned_fr q hq)⟩)
    fun _ _ _ _ ↦ ⟨hF, hK, hP⟩
  · obtain ⟨M, hM, hpa⟩ := C.capA
    obtain ⟨M', hM', hpd⟩ := C.capD
    have hpa' : (pa, 8 * M) ∈ xb ++ (X.bl ++ X.own) := List.mem_append_right _ hpa
    have hpd' : (pd, 8 * M') ∈ xb ++ (X.bl ++ X.own) := List.mem_append_right _ hpd
    have hb' : (b, 8 * m) ∈ xb ++ (X.bl ++ X.own) := List.mem_append_left _ C.blk
    have hne : (pa, 8 * M) ≠ (b, 8 * m) := fun e ↦ hS.new _ C.blk (e ▸ hX.sofar.live_of_lv hpa)
    have hne' : (pd, 8 * M') ≠ (b, 8 * m) := fun e ↦ hS.new _ C.blk (e ▸ hX.sofar.live_of_lv hpd)
    have hw1 := live_win hX.layout hS.sofar hpa' hs (x := 8 * i) (by omega)
    have hw2 := live_win hX.layout hS.sofar hpd' hs (x := 8 * i) (by omega)
    have hw3 := live_win hX.layout hS.sofar hb' hs (x := 8 * i) hi
    show Wins X.c st'.data.dmem B.ro [(_, s), (_, s), (_, s)]
    rw [G.w13, G.w14, G.w15]
    exact Wins.three hw1.1 hw2.1 hw3.1 (by rw [hB.ro]; exact List.mem_append_right _ List.mem_cons_self)
      (by rw [hB.ro]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hw3.2
      (win_apart hS.sofar (hS.sofar.live_of_lv hpa') (hS.sofar.live_of_lv hb') hne hs hs (by omega) hi)
      (win_apart hS.sofar (hS.sofar.live_of_lv hpd') (hS.sofar.live_of_lv hb') hne' hs hs (by omega) hi)
  · have go : ∀ {j r : Nat} {a : BitVec 64} {gr : Nat}, gOf σs (A.envAt X.c.k g st.data) j = a →
        gOf σs (A.envAt X.c.k g st.data) gr = a + BitVec.ofNat 64 (8 * i) →
        (B.regions (gOf σs (A.envAt X.c.k g st.data)))[r]? = some (gOf σs (A.envAt X.c.k g st.data) gr, s) →
        (Sym.bin .add .W64 (.var j) x).eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) =
          (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data).base r + BitVec.ofInt 64 0 := fun {j r a gr} h1
              h2 h3 ↦ by
      have e : (Sym.bin .add .W64 (.var j) x).eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) =
          gOf σs (A.envAt X.c.k g st.data) j + x.eval (B.envAt X.c.k (gOf σs (A.envAt X.c.k g st.data)) st'.data) :=
        add_apply _ _
      rw [e, h1, hx, ← h2]
      exact (Env.base_eq (n := s) h3).symm.trans (BitVec.add_zero _).symm
    rw [hB.al] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact go ((hgs' 208 rfl).trans C.gA) G.w13 (by rw [hR]; rfl)
    · exact go ((hgs' 212 rfl).trans C.gD) G.w14 (by rw [hR]; rfl)
    · exact go hK.blk G.w15 (by rw [hR]; rfl)

/-- **What a leaf of a loop stores**: `n` cursors more; its writes are in the block, and the rest stays. -/
theorem Pd.store (hX : X.Ok) (C : Pd X b pa pd m k cu dc xb) (hb1 : (b1, 8 * N) ∈ xb) (hne : (b1, 8 * N) ≠ (b, 8 * m))
    (hB : W3 A g1 g2 g3 s x) (hA : X.At A xb (PdQ b b1 w N m v (pv k cu dc) i P) g st) (G : L3 g1 g2 g3 b pa pd i g)
    (hn : i + n ≤ m) (hs : 8 * n ≤ s) {T : SState} (hm : Match (A.envAt X.c.k g st.data) T st'.data)
    (hw : writesWithin T [(15, 0, 8 * n)] = true)
    (hf : ∀ j < n, ∃ u : Sym, (∀ x < 8, findWrite 15 (8 * j + x) T.mem = some (u, x)) ∧
      u.eval (A.envAt X.c.k g st.data) = (A.envAt X.c.k g st.data).load 13 (8 * j) 8 +
        (A.envAt X.c.k g st.data).load 14 (8 * j) 8 * (g 220 + 18446744073709551614#64)) :
    Fill b (pv k cu dc) (i + n) st'.data.dmem ∧ Fill b1 v N st'.data.dmem ∧
      ∀ q ∈ [(15, 0, 8 * n)], ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p := by
  obtain ⟨hgs, -, ⟨σ, hS⟩, hF, hK, -⟩ := hA.p
  have hR := regions_of (hgs.base hX) hB.rs
  have h15 : (A.envAt X.c.k g st.data).regions[15]? = some (b + BitVec.ofNat 64 (8 * i), s) := by
    show (A.regions g)[15]? = _
    rw [hR, ← G.w15]
    rfl
  have h13 : (A.envAt X.c.k g st.data).base 13 = pa + BitVec.ofNat 64 (8 * i) :=
    (Env.base_eq (n := s) (show (A.regions g)[13]? = _ by rw [hR]; rfl)).trans G.w13
  have h14 : (A.envAt X.c.k g st.data).base 14 = pd + BitVec.ofNat 64 (8 * i) :=
    (Env.base_eq (n := s) (show (A.regions g)[14]? = _ by rw [hR]; rfl)).trans G.w14
  have hnw := C.wrap hS
  have hso := hm.sameOutside_within hA.wf hw
  have hld : ∀ {a : BitVec 64} {r : Nat} {f : Nat → Nat} {M : Nat}, (A.envAt X.c.k g st.data).base r =
      a + BitVec.ofNat 64 (8 * i) → m ≤ M → (a, 8 * M) ∈ X.bl ++ X.own →
      (∀ i < m, WordAt X.d0 (a + BitVec.ofNat 64 (8 * i)) 8 (f i)) → ∀ j < n,
      (A.envAt X.c.k g st.data).load r (8 * j) 8 = BitVec.ofNat 64 (f (i + j)) := fun hr hM ha hf j hj ↦ by
    have hv := hS.word hX.sofar (hf (i + j) (by omega)) fun t ht ↦ ⟨_, ha, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)⟩
    exact load_of (off := 8 * j) hr (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
      exact hv)
  obtain ⟨M, hM, hpa⟩ := C.capA
  obtain ⟨M', hM', hpd⟩ := C.capD
  refine ⟨Fill.leaf hm hF hnw hn h15 hs hso fun j hj ↦ ?_, fun a ha ↦ (hK.fill a ha).of_agree fun t ht ↦ hso _ fun hp ↦ ?_,
    fun q hq p hp ↦ ?_⟩
  · obtain ⟨u, hu, e⟩ := hf j hj
    refine ⟨u, hu, ?_⟩
    rw [e, hld h13 hM hpa C.cur j hj, hld h14 hM' hpd C.dcur j hj, hgs 220 rfl, C.gk, sub2_val C.k2, cur_val,
      BitVec.toNat_ofNat]
    rfl
  · have hap := ProverX64V3Clmul.KeccakGkr.apart_of_pairwise hS.sofar.apart.2.1 (hS.live hb1) (hS.live C.blk) hne
    have hnw1 := (hS.sofar.apart.2.2 _ (hS.live hb1)).2.1
    refine ProverAsm.Commit.X64.not_inRange_of_apart' hap hnw1 hnw ?_ (Fill.lim hnw hn h15 hp)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by omega)
  · obtain rfl := List.mem_singleton.mp hq
    exact ⟨_, C.blk, Fill.lim hnw hn h15 hp⟩

/-! ## One at a time (1328) -/

omit [Host] in
/-- One more. -/
theorem bo_g0 [Host] {E : Env} (h208 : E.vars 208 = pa) (h212 : E.vars 212 = pd) (h243 : E.vars 243 = b)
    (h : E.vars 248 = BitVec.ofNat 64 i) : BoP b pa pd (i + 1) (gOf σBo0 E) := by
  have e1 : BinOp.apply .add .W64 (E.vars 248) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
    rw [h, add_ofNat_apply]
  have e2 : ∀ {a a' : BitVec 64}, a = a' → BinOp.apply .add .W64 a (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.vars 248) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) =
        a' + BitVec.ofNat 64 (8 * (i + 1)) := fun h ↦ by rw [e1, off_word, h]
  exact ⟨e1, e2 h208, e2 h212, e2 h243⟩

omit [Host] in
/-- 1328's test. -/
theorem bo_cond [Host] {E : Env} {c : Bool} (hN : E.vars 316 = BitVec.ofNat 64 m)
    (h248 : E.vars 248 = BitVec.ofNat 64 i) (h64 : m < 2 ^ 64) (hi : i < m)
    (h : (SBool.not (.cmp .eq .W64 (.var 316) (.bin .add .W64 (.var 248) (.lit 1)))).eval E = c) :
    i + 1 = m ↔ c = false := by
  have e : (SBool.not (.cmp .eq .W64 (.var 316) (.bin .add .W64 (.var 248) (.lit 1)))).eval E = !decide (m = i + 1) := by
    show (!CmpOp.apply .eq .W64 (E.vars 316) (BinOp.apply .add .W64 (E.vars 248) (BitVec.ofNat 64 1))) = _
    rw [hN, h248, add_ofNat_apply, eq64 h64 (by omega)]
  rw [← h, e, Bool.not_eq_false', decide_eq_true_eq, eq_comm]

/-- **A predicted cursor** (1328): the next one, or 1339 after the last. -/
theorem bo_step (hX : X.Ok) (C : Pd X b pa pd m k cu dc xb) (hb1 : (b1, 8 * N) ∈ xb) (hne : (b1, 8 * N) ≠ (b, 8 * m))
    (hi : i < m) (hA : X.At bo xb (PdQ b b1 w N m v (pv k cu dc) i (BoP b pa pd i)) g st)
    (kN : i + 1 < m → ∀ g' st', X.At bo xb (PdQ b b1 w N m v (pv k cu dc) (i + 1) (BoP b pa pd (i + 1))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kC : i + 1 = m → ∀ g' st', X.At cmp xb (PdQ b b1 w N m v (pv k cu dc) m fun _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h64 : m < 2 ^ 64 := Nat.lt_trans C.lt (by decide)
  obtain ⟨hgs, -, -, -, hK, h248, G⟩ := hA.p
  have hst := fun {T : SState} {st' : MachineState} (hT : T ∈ [wBo.S0, wBo.S1])
    (hw : writesWithin T [(15, 0, 8 * 1)] = true) (hm : Match (bo.envAt X.c.k g st.data) T st'.data) ↦
    C.store (n := 1) hX hb1 hne bo_w3 hA G hi (Nat.le_refl _) hm hw fun j hj ↦
      ⟨oneK, fun x hx ↦ bo_store T hT j hj x hx, by
        obtain rfl : j = 0 := by omega
        exact oneK_eval _⟩
  refine At2.walkB hX.placed hA wBo ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne' := mt (bo_cond (E := bo.envAt X.c.k g st.data) hK.cnt h248 h64 hi hc.1).1 (by decide)
    obtain ⟨hF, hF1, hl⟩ := hst List.mem_cons_self (edgeOk2_writes ok_Bo.1) hm
    have G' := bo_g0 (E := bo.envAt X.c.k g st.data) ((hgs 208 rfl).trans C.gA) ((hgs 212 rfl).trans C.gD) hK.blk h248
    exact kN (by omega) _ st' (C.next hX hA bo_w3.rs bo_w3 hm hpc free_pred.2.2.1 ok_Bo.1 ok_Bo.2.1 hl G'.2
      (mul8_of G'.1) hF ⟨hK.blk, hK.fst, hK.start, hK.cnt, hF1⟩ G' (by decide) (by omega))
  · have he := (bo_cond (E := bo.envAt X.c.k g st.data) hK.cnt h248 h64 hi hc.1).2 rfl
    obtain ⟨hF, hF1, hl⟩ := hst (List.mem_cons_of_mem _ List.mem_cons_self) (edgeOk2_writes ok_Bo.2.2.1) hm
    exact kC he _ st' (Px.next0 (B := cmp) hX hA bo_w3.rs rfl rfl rfl (bd := []) rfl (fun q hq ↦ absurd hq
        List.not_mem_nil) hm hpc
      free_pred.2.2.2 ok_Bo.2.2.1 ok_Bo.2.2.2 (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ .inr (hl q hq))
      fun _ _ _ _ ↦ ⟨he ▸ hF, ⟨hK.blk, hK.fst, hK.start, hK.cnt, hF1⟩, trivial⟩)

/-- **The predicted cursors one at a time** (1328 to 1339). -/
theorem bo_walk (hX : X.Ok) (C : Pd X b pa pd m k cu dc xb) (hb1 : (b1, 8 * N) ∈ xb) (hne : (b1, 8 * N) ≠ (b, 8 * m))
    (kC : ∀ g' st', X.At cmp xb (PdQ b b1 w N m v (pv k cu dc) m fun _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + (u + 1) = m →
      X.At bo xb (PdQ b b1 w N m v (pv k cu dc) i (BoP b pa pd i)) g st → Eventually (step1 Host.exe) R st := by
  intro u
  induction u with
  | zero => exact fun i g st hi hA ↦ bo_step hX C hb1 hne (by omega) hA (fun h ↦ absurd h (by omega)) fun _ ↦ kC
  | succ u ih =>
    exact fun i g st hi hA ↦ bo_step hX C hb1 hne (by omega) hA (fun _ g' st' ↦ ih (i + 1) g' st' (by omega)) fun _ ↦ kC

/-! ## Eight at a time (1299) -/

omit [Host] in
/-- Eight more. -/
theorem bv_g0 [Host] {E : Env} (h208 : E.vars 208 = pa) (h212 : E.vars 212 = pd) (h243 : E.vars 243 = b)
    (h : E.vars 244 = BitVec.ofNat 64 (8 * i)) : BvP b pa pd (i + 8) (gOf σBv0 E) := by
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 64) (E.vars 244) = BitVec.ofNat 64 (8 * (i + 8)) := by
    rw [h, add_ofNat_apply]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have e2 : ∀ {a a' : BitVec 64}, a = a' → BinOp.apply .add .W64 a (BinOp.apply .add .W64 (BitVec.ofNat 64 64)
      (E.vars 244)) = a' + BitVec.ofNat 64 (8 * (i + 8)) := fun h ↦ by rw [e1, add_apply, h]
  exact ⟨e1, e2 h208, e2 h212, e2 h243⟩

omit [Host] in
/-- From 1299's end to 1328. -/
theorem bv_g2 [Host] {E : Env} (h208 : E.vars 208 = pa) (h212 : E.vars 212 = pd) (h243 : E.vars 243 = b)
    (h : (Sym.reg .rax).eval E = BitVec.ofNat 64 i) : BoP b pa pd i (gOf σBv2 E) := by
  have e2 : ∀ {a a' : BitVec 64}, a = a' → BinOp.apply .add .W64 a (BinOp.apply .mul .W64 ((Sym.reg .rax).eval E)
      (BitVec.ofNat 64 8)) = a' + BitVec.ofNat 64 (8 * i) := fun e ↦ by rw [h, off_word, e]
  exact ⟨h, e2 h208, e2 h212, e2 h243⟩

omit [Host] in
/-- 1299's test. -/
theorem bv_cond [Host] {E : Env} {c : Bool} {e : Nat} (hs : (Sym.reg .rsi).eval E = BitVec.ofNat 64 (8 * e))
    (h244 : E.vars 244 = BitVec.ofNat 64 (8 * i)) (h64 : 8 * e < 2 ^ 64) (hi : i + 8 ≤ e)
    (h : (SBool.not (.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.lit 64) (.var 244)))).eval E = c) :
    i + 8 = e ↔ c = false := by
  have e' : (SBool.not (.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.lit 64) (.var 244)))).eval E =
      !decide (8 * e = 64 + 8 * i) := by
    show (!CmpOp.apply .eq .W64 ((Sym.reg .rsi).eval E) (BinOp.apply .add .W64 (BitVec.ofNat 64 64) (E.vars 244))) = _
    rw [hs, h244, add_ofNat_apply, eq64 h64 (by omega)]
  rw [← h, e', Bool.not_eq_false', decide_eq_true_eq]
  omega

/-- The registers of the loop of eight: its end (RSI, bytes) and the entries it stores (RAX), `e`. -/
@[expose] def BvR (e : Nat) (md : MachineData) : Prop :=
  reg md .rsi = BitVec.ofNat 64 (8 * e) ∧ reg md .rax = BitVec.ofNat 64 e

/-- **Eight predicted cursors** (1299): the next eight, the last ones (1328), or 1339. -/
theorem bv_step (hX : X.Ok) (C : Pd X b pa pd m k cu dc xb) (hb1 : (b1, 8 * N) ∈ xb) (hne : (b1, 8 * N) ≠ (b, 8 * m))
    {e : Nat} (he : e ≤ m) (hi : i + 8 ≤ e) (hnx : i + 8 ≠ e → i + 16 ≤ e)
    (hA : X.At bv xb (PdQ b b1 w N m v (pv k cu dc) i (BvP b pa pd i)) g st) (hr : BvR e st.data)
    (kN : i + 8 ≠ e → ∀ g' st', X.At bv xb (PdQ b b1 w N m v (pv k cu dc) (i + 8) (BvP b pa pd (i + 8))) g' st' →
      BvR e st'.data → Eventually (step1 Host.exe) R st')
    (kO : e < m → ∀ g' st', X.At bo xb (PdQ b b1 w N m v (pv k cu dc) e (BoP b pa pd e)) g' st' →
      Eventually (step1 Host.exe) R st')
    (kC : ∀ g' st', X.At cmp xb (PdQ b b1 w N m v (pv k cu dc) m fun _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h60 := C.lt
  have h64 : m < 2 ^ 64 := by omega
  have h64' : 8 * e < 2 ^ 64 := by omega
  obtain ⟨hgs, -, -, -, hK, h244, G⟩ := hA.p
  have h208 : g 208 = pa := (hgs 208 rfl).trans C.gA
  have h212 : g 212 = pd := (hgs 212 rfl).trans C.gD
  have hst := fun {T : SState} {st' : MachineState} (hT : T ∈ [wBv.S0, wBv.S1, wBv.S2])
    (hw : writesWithin T [(15, 0, 8 * 8)] = true) (hm : Match (bv.envAt X.c.k g st.data) T st'.data) ↦
    C.store (n := 8) hX hb1 hne bv_w3 hA G (by omega) (Nat.le_refl _) hm hw fun j hj ↦
      ⟨laneK (8 * j), fun x hx ↦ bv_store T hT j hj x hx, laneK_eval _ _⟩
  have hcm : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.var 316) (.reg .rax)).eval (bv.envAt X.c.k g st.data) = c →
      (m = e ↔ c = true) := fun {c} hc ↦ by
    have e' : (SBool.cmp .eq .W64 (.var 316) (.reg .rax)).eval (bv.envAt X.c.k g st.data) = decide (m = e) := by
      show CmpOp.apply .eq .W64 (g 316) (reg st.data .rax) = _
      rw [hK.cnt, hr.2, eq64 h64 (by omega)]
    rw [← hc, e', decide_eq_true_eq]
  refine At2.walkB hX.placed hA wBv ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne' := mt (bv_cond (E := bv.envAt X.c.k g st.data) hr.1 h244 h64' hi hc.1).1 (by decide)
    obtain ⟨hF, hF1, hl⟩ := hst List.mem_cons_self (edgeOk2_writes ok_Bv.1) hm
    have G' := bv_g0 (E := bv.envAt X.c.k g st.data) h208 h212 hK.blk h244
    exact kN hne' _ st' (C.next hX hA bv_w3.rs bv_w3 hm hpc free_pred.2.1.1 ok_Bv.1 ok_Bv.2.1 hl G'.2 G'.1 hF
      ⟨hK.blk, hK.fst, hK.start, hK.cnt, hF1⟩ G' (by decide) (by have := hnx hne'; omega))
      ⟨(hm.regs _ _ bv_regs.2.1).trans hr.1, (hm.regs _ _ bv_regs.2.2).trans hr.2⟩
  · have hz := (bv_cond (E := bv.envAt X.c.k g st.data) hr.1 h244 h64' hi hc.2.1).2 rfl
    have hme := (hcm hc.1).2 rfl
    obtain ⟨hF, hF1, hl⟩ := hst (List.mem_cons_of_mem _ List.mem_cons_self) (edgeOk2_writes ok_Bv.2.2.1) hm
    exact kC _ st' (Px.next0 (B := cmp) hX hA bv_w3.rs rfl rfl rfl (bd := []) rfl (fun q hq ↦ absurd hq
        List.not_mem_nil) hm hpc
      free_pred.2.2.2 ok_Bv.2.2.1 ok_Bv.2.2.2.1 (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ .inr (hl q hq))
      fun _ _ _ _ ↦ ⟨(hz.trans hme.symm) ▸ hF, ⟨hK.blk, hK.fst, hK.start, hK.cnt, hF1⟩, trivial⟩)
  · have hz := (bv_cond (E := bv.envAt X.c.k g st.data) hr.1 h244 h64' hi hc.2.1).2 rfl
    have hme := mt (hcm hc.1).1 (by decide)
    obtain ⟨hF, hF1, hl⟩ := hst (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (edgeOk2_writes ok_Bv.2.2.2.2.1) hm
    have G' := bv_g2 (E := bv.envAt X.c.k g st.data) h208 h212 hK.blk hr.2
    exact kO (by omega) _ st' (C.next hX hA bv_w3.rs bo_w3 hm hpc free_pred.2.1.2 ok_Bv.2.2.2.2.1 ok_Bv.2.2.2.2.2 hl G'.2
      (mul8_of G'.1) (hz ▸ hF) ⟨hK.blk, hK.fst, hK.start, hK.cnt, hF1⟩ G' (by decide) (by omega))

/-- **The predicted cursors from 1299 to 1339**, `e` a multiple of eight. -/
theorem bv_walk (hX : X.Ok) (C : Pd X b pa pd m k cu dc xb) (hb1 : (b1, 8 * N) ∈ xb) (hne : (b1, 8 * N) ≠ (b, 8 * m))
    {e : Nat} (he : e ≤ m) (kC : ∀ g' st', X.At cmp xb (PdQ b b1 w N m v (pv k cu dc) m fun _ ↦ True) g' st' →
      Eventually (step1 Host.exe) R st') :
    ∀ (u i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + 8 * (u + 1) = e →
      X.At bv xb (PdQ b b1 w N m v (pv k cu dc) i (BvP b pa pd i)) g st → BvR e st.data →
      Eventually (step1 Host.exe) R st := by
  have last : e < m → ∀ g' st', X.At bo xb (PdQ b b1 w N m v (pv k cu dc) e (BoP b pa pd e)) g' st' →
      Eventually (step1 Host.exe) R st' := fun h g' st' hA ↦
    bo_walk hX C hb1 hne kC (m - e - 1) e g' st' (by omega) hA
  intro u
  induction u with
  | zero =>
    exact fun i g st hi hA hr ↦ bv_step hX C hb1 hne he (by omega) (by omega) hA hr (fun h ↦ absurd (by omega) h) last kC
  | succ u ih =>
    exact fun i g st hi hA hr ↦ bv_step hX C hb1 hne he (by omega) (by omega) hA hr
      (fun _ g' st' ↦ ih (i + 8) g' st' (by omega)) last kC

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
