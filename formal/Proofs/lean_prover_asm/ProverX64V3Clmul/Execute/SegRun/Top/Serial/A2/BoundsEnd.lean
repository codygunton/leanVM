module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Bounds
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Div

/-!
# `segments::run`'s part a2 (x86-64): the bounds' loop and the last bounds

- `bl_turn`: a turn of the loop (1621), to the next one or to the last bounds (1657), `segs` odd or even;
- `bz_step`, `be_step`: the last bounds, to 1707;
- `bounds_walk`: from 1451 to 1707.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace (mul_apply)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

public section

variable [Host] {X : Px a2Fx} {g : Nat → BitVec 64} {st st' : MachineState} {b : BitVec 64} {s n c : Nat}
  {R : MachineState → Prop} {nb : List Region} {Q : (Nat → BitVec 64) → DataMem → Prop}

/-- **The divisions' ghosts do not matter** to a cut's facts that do not read them. -/
theorem in_div (hQ : ∀ g' j x d, 283 ≤ j → j ≤ 286 → Q g' d → Q (setG g' j x) d) :
    ∀ g' j x d, 283 ≤ j → j ≤ 286 → X.In nb Q g' d → X.In nb Q (setG g' j x) d := fun g' j x _ h1 h2 h ↦
  ⟨fun i hi ↦ (setG_ne fun e ↦ by
    have hi' : i < 227 ∨ i = 318 := of_decide_eq_true hi
    omega).trans (h.1 i hi), h.2.1, h.2.2.1, hQ g' j x _ h1 h2 h.2.2.2⟩

/-- The bytes a turn may write are the block's. -/
theorem lim_in {E : Env} {σ : RtState} {d : DataMem} (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    (hb : (b, 8 * (s + 1)) ∈ nb) {r i m k : Nat} (h : i + m ≤ s + 1)
    (hr : E.regions[r]? = some (b + BitVec.ofNat 64 (8 * i), k)) :
    ∀ p, InLim E [(r, 0, 8 * m)] p → InRegions nb p := fun _ hp ↦
  ⟨_, hb, Fill.lim (N := s + 1) (hS.sofar.apart.2.2 _ (hS.live hb)).2.1 h hr hp⟩

/-- **A turn** (1621). -/
theorem bl_turn (hX : X.Ok) (B : BdN X s n) (hnb : (b, 8 * (s + 1)) ∈ nb) (hc : c + 2 ≤ 2 * (s / 2))
    (hA : X.At bl nb (BlQ b n s c) g st)
    (kN : c + 2 < 2 * (s / 2) → ∀ g' st', X.At bl nb (BlQ b n s (c + 2)) g' st' → Eventually (step1 Host.exe) R st')
    (kO : c + 2 = 2 * (s / 2) → s % 2 = 1 → ∀ g' st', X.At bz nb (BzQ b n s (c + 2)) g' st' →
      Eventually (step1 Host.exe) R st')
    (kE : c + 2 = 2 * (s / 2) → s % 2 = 0 → ∀ g' st', X.At bzE nb (BzQ b n s (c + 2)) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hgs := hA.p.1
  have hlt := B.lt
  have h2 := B.two
  have h201 : g 201 = BitVec.ofNat 64 s := (hgs 201 rfl).trans B.segs
  have h202 : g 202 = BitVec.ofNat 64 n := (hgs 202 rfl).trans B.cnt
  have h203 : g 203 = BitVec.ofNat 64 (n - 6) := (hgs 203 rfl).trans B.six
  refine bl_walk hX.placed hA (fun h ↦ by
      have h' := (ProverX64V3Clmul.Execute.Ends.ofNat_eq_zero (v := s) (by omega)).1 (h201.symm.trans h)
      omega) (fun _ _ _ _ _ _ ↦ Iff.rfl)
    (in_div fun g' j x d h1 h2 ⟨e1, e2, e3, e4, e5⟩ ↦ ⟨e1, (setG_ne (by omega)).trans e2, (setG_ne (by omega)).trans e3,
      (setG_ne (by omega)).trans e4, (setG_ne (by omega)).trans e5⟩) fun hA1 lf hlf st' hH ↦ ?_
  obtain ⟨T, e, cs, rfl, hT, okO, okE, okN⟩ := bl_ends hlf
  obtain ⟨hm, hcd, hpc⟩ := hH
  obtain ⟨-, -, ⟨σ, hS⟩, hF, h280, h282, h281, h287⟩ := hA1.p
  have l1 : ∀ j, j < 283 → blG g j = g j := fun j hj ↦ divG_low g _ _ (.inl hj)
  have e201 : blG g 201 = BitVec.ofNat 64 s := (l1 201 (by decide)).trans h201
  have e202 : blG g 202 = BitVec.ofNat 64 n := (l1 202 (by decide)).trans h202
  have hend := end_cond (E := bl.envAt X.c.k (blG g) st.data) e201 hlt h282 (by omega) hcd.1
  have hreg : (bl.envAt X.c.k (blG g) st.data).regions[13]? = some (b + BitVec.ofNat 64 (8 * c), 16) := by
    rw [← h287]
    rfl
  have hF' := bl_fill B hnb (by omega) hA1 ((l1 281 (by decide)).symm.trans h281) h203 h201 hT hm
    (hm.sameOutside_within hA1.wf (edgeOk2_writes okN))
  have hlim : ∀ q ∈ [(13, 0, 16)], q ∈ ([] : List (Nat × Nat × Nat)) ∨
      ∀ p, InLim (bl.envAt X.c.k (blG g) st.data) [q] p → InRegions nb p := fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    exact .inr (lim_in hS hnb (m := 2) (by omega) hreg)
  cases e with
  | false =>
    have hne : c + 2 ≠ 2 * (s / 2) := fun h ↦ absurd (hend.1 h.symm) (by decide)
    obtain ⟨g1, g2, g3⟩ := bl_gnext (E := bl.envAt X.c.k (blG g) st.data) e202 B.n6 h280 h282 h281
    refine kN (by omega) _ st' (Px.next (B := bl) (ws := [(287, 16)]) (ro := []) (bd := []) (ws0 := [(287, 16)]) (limF := [])
      hX hA1 rfl rfl rfl (by decide) rfl hm hpc (by decide) okN ok_Bl32a.2.2.2.2.2 (by decide) hlim (fun σ' hS' _ ↦
        ⟨?_, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩) fun _ _ _ _ ↦ ⟨hF', h280, g1, g2, g3⟩)
    · have W := bl_win hX hS' hnb (i := c + 2) (m := 2) (by decide) (by omega)
      show Wins X.c st'.data.dmem _ [(gOf σBl32a1 (bl.envAt X.c.k (blG g) st.data) 287, 16)]
      rw [g3]
      exact Wins.one W.1 fun _ ↦ W.2
    · obtain rfl := List.mem_singleton.mp hq
      rw [Env.base_eq (env := bl.envAt X.c.k (gOf σBl32a1 (bl.envAt X.c.k (blG g) st.data)) st'.data) (r := 13) (n := 16)
        (show (bl.regions _)[13]? = _ from rfl)]
      exact (BitVec.add_zero _).symm
  | true =>
    have he : c + 2 = 2 * (s / 2) := (hend.2 rfl).symm
    obtain ⟨g1, g2, g3⟩ := bl_gend (E := bl.envAt X.c.k (blG g) st.data) e201 h280 h282
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · refine kE he h0 _ st' (Px.next (B := bzE) (ws := [(315, 8)]) (ro := []) (bd := []) (ws0 := [(287, 16)]) (limF := [])
        hX hA1 rfl rfl rfl (by decide) rfl hm hpc (by decide) okE ok_Bl32a.2.2.2.1 (by decide) hlim (fun σ' hS' _ ↦
          ⟨?_, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩) fun _ _ _ _ ↦ ⟨hF', h280, g1, g2, g3⟩)
      · have W := bl_win hX hS' hnb (i := s) (m := 1) (by decide) (by omega)
        show Wins X.c st'.data.dmem _ [(gOf σBl32a0 (bl.envAt X.c.k (blG g) st.data) 315, 8)]
        rw [g3]
        exact Wins.one W.1 fun _ ↦ W.2
      · obtain rfl := List.mem_singleton.mp hq
        rw [Env.base_eq (env := bzE.envAt X.c.k (gOf σBl32a0 (bl.envAt X.c.k (blG g) st.data)) st'.data) (r := 13) (n := 8)
          (show (bzE.regions _)[13]? = _ from rfl)]
        exact (BitVec.add_zero _).symm
    · refine kO he h1 _ st' (Px.next (B := bz) (ws := [(288, 8), (315, 8)]) (ro := []) (bd := []) (ws0 := [(287, 16)])
        (limF := []) hX hA1 rfl rfl rfl (by decide) rfl hm hpc (by decide) okO ok_Bl32a.2.1 (by decide) hlim
        (fun σ' hS' _ ↦ ⟨?_, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩)
        fun _ _ _ _ ↦ ⟨hF', h280, g1, g2, g3⟩)
      · have W1 := bl_win hX hS' hnb (i := c + 2) (m := 1) (by decide) (by omega)
        have W2 := bl_win hX hS' hnb (i := s) (m := 1) (by decide) (by omega)
        show Wins X.c st'.data.dmem _ [(gOf σBl32a0 (bl.envAt X.c.k (blG g) st.data) 288, 8),
          (gOf σBl32a0 (bl.envAt X.c.k (blG g) st.data) 315, 8)]
        rw [g2, g3]
        refine Wins.two W1.1 W2.1 (fun _ ↦ W1.2) (fun _ ↦ W2.2) ?_
        have hw := (hS'.sofar.apart.2.2 _ (hS'.live hnb)).2.1
        unfold Apart
        rw [off_toNat hw (x := 8 * (c + 2)) (by omega), off_toNat hw (x := 8 * s) (by omega)]
        omega
      · change q ∈ [_, _] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [Env.base_eq (env := bz.envAt X.c.k (gOf σBl32a0 (bl.envAt X.c.k (blG g) st.data)) st'.data) (r := 13) (n := 8)
            (show (bz.regions _)[13]? = _ from rfl)]
          exact (BitVec.add_zero _).symm
        · rw [Env.base_eq (env := bz.envAt X.c.k (gOf σBl32a0 (bl.envAt X.c.k (blG g) st.data)) st'.data) (r := 14) (n := 8)
            (show (bz.regions _)[14]? = _ from rfl)]
          exact (BitVec.add_zero _).symm

/-- **The loop**, by induction on the turns left. -/
theorem bl_loop (hX : X.Ok) (B : BdN X s n) (hnb : (b, 8 * (s + 1)) ∈ nb)
    (kO : s % 2 = 1 → ∀ g' st', X.At bz nb (BzQ b n s (s - 1)) g' st' → Eventually (step1 Host.exe) R st')
    (kE : s % 2 = 0 → ∀ g' st', X.At bzE nb (BzQ b n s s) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (N m : Nat) (g : Nat → BitVec 64) (st : MachineState), m + 1 ≤ s / 2 → s / 2 ≤ m + 1 + N →
      X.At bl nb (BlQ b n s (2 * m)) g st → Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro m g st h1 h2 hA
    refine bl_turn hX B hnb (by omega) hA (fun h ↦ by omega) (fun h h' g' st' hB ↦ kO h' g' st' ?_)
      fun h h' g' st' hB ↦ kE h' g' st' ?_
    · rwa [show 2 * m + 2 = s - 1 by omega] at hB
    · rwa [show 2 * m + 2 = s by omega] at hB
  | succ N ih =>
    intro m g st h1 h2 hA
    refine bl_turn hX B hnb (by omega) hA (fun h g' st' hB ↦ ih (m + 1) g' st' (by omega) (by omega) hB)
      (fun h h' g' st' hB ↦ kO h' g' st' ?_) fun h h' g' st' hB ↦ kE h' g' st' ?_
    · rwa [show 2 * m + 2 = s - 1 by omega] at hB
    · rwa [show 2 * m + 2 = s by omega] at hB

/-! ## The last bounds -/

/-- The last bound, from the quotient 285, whole or its low 32 bits. -/
@[expose] def lastS (w : Bool) : Sym :=
  .bin .add .W64 (.lit 5) (if w then .un .trunc .W32 (.var 285) else .var 285)

omit [Host] in
theorem lastS_eval [Kraken.Labels] {E : Env} {w : Bool} (h : E.vars 285 = BitVec.ofNat 64 (n - 6)) (h6 : 6 ≤ n)
    (h32 : n < 2 ^ 32) : (lastS w).eval E = BitVec.ofNat 64 (n - 1) := by
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 5) (BitVec.ofNat 64 (n - 6)) = BitVec.ofNat 64 (n - 1) := by
    rw [ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, show 5 + (n - 6) = n - 1 by omega]
  cases w with
  | false =>
    show BinOp.apply .add .W64 (BitVec.ofNat 64 5) (E.vars 285) = _
    rw [h, e]
  | true =>
    show BinOp.apply .add .W64 (BitVec.ofNat 64 5) (UnOp.apply .trunc .W32 (E.vars 285)) = _
    rw [h, trunc_small (by omega), e]

/-- The ghosts at 1707. -/
@[expose] def σLast (w : Bool) : List (Nat × Sym) := [(289, lastS w), (290, .var 280)]
@[expose] def σLastE (w : Bool) : List (Nat × Sym) := (282, .bin .sub .W64 (.var 282) (.lit 1)) :: σLast w

omit [Host] in
/-- What an end of the odd count's walks gives. -/
theorem bz_ends {lf : Leaf} (h : lf ∈ bzTail) : ∃ (T : SState) (w : Bool), lf.S = T ∧ lf.stop = .at 1707 ∧
    (∀ x < 8, findWrite 13 (0 + x) T.mem = some (b5 283, x)) ∧ (∀ x < 8, findWrite 14 (0 + x) T.mem = some (lastS w, x)) ∧
    edgeOk2 (σLast w) bz bw 13 T [(14, 0, 8), (13, 0, 8), (0, 0, 2400)] = true ∧
    (bz.dirty ++ [(0, 0, 2400)]).all (covered (σLast w) [] bz bw) = true ∧
    writesWithin T [(14, 0, 8), (13, 0, 8), (0, 120, 128)] = true := by
  unfold bzTail at h
  rw [wBz32a, wBz32b, wBz64a, wBz64b] at h
  simp only [Option.getD_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | rfl) | rfl) | rfl
  · exact ⟨_, true, rfl, rfl, by decide +kernel, by decide +kernel, ok_Bz32a.1, ok_Bz32a.2, by decide +kernel⟩
  · exact ⟨_, false, rfl, rfl, by decide +kernel, by decide +kernel, ok_Bz32b.1, ok_Bz32b.2, by decide +kernel⟩
  · exact ⟨_, true, rfl, rfl, by decide +kernel, by decide +kernel, ok_Bz64a.1, ok_Bz64a.2, by decide +kernel⟩
  · exact ⟨_, false, rfl, rfl, by decide +kernel, by decide +kernel, ok_Bz64b.1, ok_Bz64b.2, by decide +kernel⟩

omit [Host] in
/-- What an end of the even count's walks gives. -/
theorem be_ends {lf : Leaf} (h : lf ∈ beTail) : ∃ (T : SState) (w : Bool), lf.S = T ∧ lf.stop = .at 1707 ∧
    (∀ x < 8, findWrite 13 (0 + x) T.mem = some (lastS w, x)) ∧
    edgeOk2 (σLastE w) bzE bw 13 T [(13, 0, 8), (0, 0, 2400)] = true ∧
    (bzE.dirty ++ [(0, 0, 2400)]).all (covered (σLastE w) [] bzE bw) = true ∧
    writesWithin T [(13, 0, 8), (0, 120, 128)] = true := by
  unfold beTail at h
  rw [wBzE32, wBzE64] at h
  simp only [Option.getD_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_, true, rfl, rfl, by decide +kernel, ok_BzE32.1, ok_BzE32.2, by decide +kernel⟩
  · exact ⟨_, false, rfl, rfl, by decide +kernel, ok_BzE64.1, ok_BzE64.2, by decide +kernel⟩

/-- **The block's window at 1707**: its first entry, read-only. -/
theorem bw_win (hX : X.Ok) {σ : RtState} {d : DataMem} (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    (hnb : (b, 8 * (s + 1)) ∈ nb) {g' : Nat → BitVec 64} (h280 : g' 280 = b) (h290 : g' 290 = b) {m : MachineData} :
    Wins X.c d bw.ro (([(290, 8)] : List (Nat × Nat)).map fun q ↦ (g' q.1, q.2)) ∧
      ∀ q ∈ bw.aliases, q.1.eval (bw.envAt X.c.k g' m) = (bw.envAt X.c.k g' m).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  constructor
  · have W := bl_win hX hS hnb (i := 0) (m := 1) (by decide) (by omega)
    show Wins X.c d bw.ro [(g' 290, 8)]
    rw [h290, ← show b + BitVec.ofNat 64 (8 * 0) = b from BitVec.add_zero b]
    exact Wins.one W.1 fun _ ↦ W.2
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rw [Env.base_eq (env := bw.envAt X.c.k g' m) (r := 13) (n := 8) (show (bw.regions g')[13]? = _ from rfl)]
    show g' 280 = g' 290 + BitVec.ofInt 64 0
    rw [h280, h290]
    exact (BitVec.add_zero _).symm

/-- **A word that a leaf stores in the block**, and the words that it leaves. -/
theorem fill_one {E : Env} {T : SState} {i r : Nat} {u : Sym} (hm : Match E T st'.data)
    (hr : E.regions[r]? = some (b + BitVec.ofNat 64 (8 * i), 8)) (hw : ∀ x < 8, findWrite r (0 + x) T.mem = some (u, x))
    {v : Nat} (hv : (u.eval E).toNat = v) : WordAt st'.data.dmem (b + BitVec.ofNat 64 (8 * i)) 8 v := by
  have h := LibcWitness.wordAt_of_write hm hr (o := 0) (n := 8) (by decide) hw (x := v) (by
    rw [hv]
    exact Nat.mod_eq_of_lt (hv ▸ (u.eval E).isLt))
  rwa [show b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at h

/-- **The words before the last ones stay**: the ranges `lim` are the frame's or at entry `c` or past it. -/
theorem fill_keep (hX : X.Ok) {σ : RtState} {A : Cut2} (hA : X.At A nb Q g st) {ws0 : List (Nat × Nat)}
    (hA0 : A.rs = baseRs ++ ws0) (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ st.data.dmem)
    (hnb : (b, 8 * (s + 1)) ∈ nb) (hcs : c ≤ s) (hF : Fill b (bd n s) c st.data.dmem) {lim : List (Nat × Nat × Nat)}
    (hso : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt X.c.k g st.data) lim))
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 2400) ∨ ∃ i, c ≤ i ∧ i ≤ s ∧ q.2 = (0, 8) ∧
      (A.envAt X.c.k g st.data).regions[q.1]? = some (b + BitVec.ofNat 64 (8 * i), 8)) :
    Fill b (bd n s) c st'.data.dmem := fun i hi ↦ (hF i hi).of_agree fun x hx ↦ hso _ fun ⟨q, hq, b', k', hb, h1, h2⟩ ↦ by
  have hw := (hS.sofar.apart.2.2 _ (hS.live hnb)).2.1
  have hin : InRange b (8 * (s + 1)) (b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 x) :=
    ProverX64V3Clmul.Hints.inRange_off (by omega)
  rcases hl q hq with ⟨h0, h24⟩ | ⟨j, hj, hjs, e2, e⟩
  · have hreg : (A.envAt X.c.k g st.data).regions[0]? = some (X.c.R - 8#64, 2456) :=
      (base_get (hA.p.1.base hX) hA0 (by decide)).trans rfl
    refine (hS.sofar.live_safe (hS.live hnb) hin).2 (scratchRet_of_scratch (Merge.frameLim_scratch hS.sofar hreg (lim := [q])
      (fun q' hq' ↦ ?_) ⟨q, List.mem_singleton_self _, b', k', hb, h1, h2⟩))
    rw [List.mem_singleton.mp hq']
    exact ⟨h0, by omega⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans hb))
    rw [e2] at h1
    dsimp only at h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, off_toNat hw (by omega), off_toNat hw (by omega)] at h1
    omega

omit [Host] in
/-- The last bound is `n - 1`. -/
theorem bd_last (h : 0 < s) (h6 : 6 ≤ n) : bd n s s = n - 1 := by
  rw [bd, Nat.mul_div_cancel_left _ h]
  omega

/-- **The last bounds of an odd count** (1657 to 1707). -/
theorem bz_step (hX : X.Ok) (B : BdN X s n) (hnb : (b, 8 * (s + 1)) ∈ nb) (hodd : s % 2 = 1)
    (hA : X.At bz nb (BzQ b n s (s - 1)) g st)
    (kW : ∀ g' st', X.At bw nb (BwQ b n s) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hgs := hA.p.1
  have hlt := B.lt
  have h2 := B.two
  have h6 := B.n6
  have hpr := B.prod
  have h201 : g 201 = BitVec.ofNat 64 s := (hgs 201 rfl).trans B.segs
  have h203 : g 203 = BitVec.ofNat 64 (n - 6) := (hgs 203 rfl).trans B.six
  have hsn : (g 201).toNat = s := by rw [h201, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine bz_walk hX.placed hA (fun h ↦ by rw [h] at hsn; simp at hsn; omega) (by rw [hsn]; exact hodd)
    (fun _ _ _ _ _ _ ↦ Iff.rfl)
    (in_div fun g' j x d h1 h2 ⟨e1, e2, e3, e4, e5⟩ ↦ ⟨e1, (setG_ne (by omega)).trans e2, (setG_ne (by omega)).trans e3,
      (setG_ne (by omega)).trans e4, (setG_ne (by omega)).trans e5⟩) fun hA1 lf hlf st' hH ↦ ?_
  obtain ⟨T, w, hT, hstop, s13, s14, hok, hcv, hww⟩ := bz_ends hlf
  obtain ⟨hm, -, hpc⟩ := hH
  rw [hT] at hm
  rw [hstop] at hpc
  obtain ⟨-, -, ⟨σ, hS⟩, hF, h280, h282, h288, h315⟩ := hA1.p
  have e282 : g 282 = BitVec.ofNat 64 (s - 1) := hA.p.2.2.2.2.2.1
  have hle : (s - 1) * (n - 6) ≤ s * (n - 6) := Nat.mul_le_mul_right _ (by omega)
  have y1 : (BinOp.apply .mul .W64 (g 282) (g 203)).toNat = (s - 1) * (n - 6) := by
    rw [e282, h203, mul_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have y2 : (BinOp.apply .mul .W64 (g 203) (g 201)).toNat = s * (n - 6) := by
    rw [h203, h201, mul_apply, BitVec.toNat_ofNat, Nat.mul_comm (n - 6) s, Nat.mod_eq_of_lt (by omega)]
  have v283 : bzG g 283 = BitVec.ofNat 64 ((s - 1) * (n - 6) / s) := by rw [bzG, divG_283, hsn, y1]
  have v285 : bzG g 285 = BitVec.ofNat 64 (n - 6) := by
    rw [bzG, divG_285, hsn, y2, Nat.mul_div_cancel_left _ (by omega)]
  have r13 : (bz.envAt X.c.k (bzG g) st.data).regions[13]? = some (b + BitVec.ofNat 64 (8 * (s - 1)), 8) := by
    rw [← h288]
    rfl
  have r14 : (bz.envAt X.c.k (bzG g) st.data).regions[14]? = some (b + BitVec.ofNat 64 (8 * s), 8) := by
    rw [← h315]
    rfl
  have g289 := lastS_eval (E := bz.envAt X.c.k (bzG g) st.data) (w := w) v285 h6 B.n32
  have hF' : Fill b (bd n s) (s + 1) st'.data.dmem := fun i hi ↦ by
    rcases Nat.lt_or_ge i (s - 1) with h | h
    · refine fill_keep hX hA1 (ws0 := [(288, 8), (315, 8)]) rfl hS hnb (by omega) hF
        (hm.sameOutside_within hA1.wf (edgeOk2_writes hok)) (fun q hq ↦ ?_) i h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inr ⟨s, by omega, by omega, rfl, r14⟩
      · exact .inr ⟨s - 1, by omega, by omega, rfl, r13⟩
      · exact .inl ⟨rfl, by decide⟩
    · rcases (show i = s - 1 ∨ i = s by omega) with rfl | rfl
      · exact fill_one hm r13 s13 (b5_eval (c := s - 1) v283 (by omega) rfl)
      · refine fill_one hm r14 s14 ?_
        rw [g289, BitVec.toNat_ofNat, bd_last (by omega) h6, Nat.mod_eq_of_lt (by have := B.n32; omega)]
  refine kW _ st' (Px.next (B := bw) (ws := [(290, 8)]) (ro := [13]) (bd := []) (ws0 := [(288, 8), (315, 8)])
    (limF := [(0, 0, 2400)]) hX hA1 rfl rfl rfl (by decide) rfl hm hpc (by cases w <;> decide) hok hcv (by decide)
        (fun q hq ↦ ?_)
    (fun σ' hS' _ ↦ ⟨(bw_win hX hS' hnb (g' := gOf (σLast w) (bz.envAt X.c.k (bzG g) st.data)) h280 h280
        (m := st'.data)).1, (bw_win hX hS' hnb (g' := gOf (σLast w) (bz.envAt X.c.k (bzG g) st.data)) h280 h280).2,
      fun q hq ↦ absurd hq List.not_mem_nil⟩) fun _ _ _ _ ↦ ⟨hF', h280, h282, g289, h280⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inr (lim_in hS hnb (m := 1) (by omega) r14)
  · exact .inr (lim_in hS hnb (m := 1) (by omega) r13)
  · exact .inl List.mem_cons_self

/-- **The last bound of an even count** (1657 to 1707). -/
theorem be_step (hX : X.Ok) (B : BdN X s n) (hnb : (b, 8 * (s + 1)) ∈ nb) (heven : s % 2 = 0)
    (hA : X.At bzE nb (BzQ b n s s) g st)
    (kW : ∀ g' st', X.At bw nb (BwQ b n s) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hgs := hA.p.1
  have hlt := B.lt
  have h2 := B.two
  have h6 := B.n6
  have hpr := B.prod
  have h201 : g 201 = BitVec.ofNat 64 s := (hgs 201 rfl).trans B.segs
  have h203 : g 203 = BitVec.ofNat 64 (n - 6) := (hgs 203 rfl).trans B.six
  have hsn : (g 201).toNat = s := by rw [h201, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine bzE_walk hX.placed hA (fun h ↦ by rw [h] at hsn; simp at hsn; omega) (by rw [hsn]; exact heven)
    (fun _ _ _ _ _ _ ↦ Iff.rfl)
    (in_div fun g' j x d h1 h2 ⟨e1, e2, e3, e4, e5⟩ ↦ ⟨e1, (setG_ne (by omega)).trans e2, (setG_ne (by omega)).trans e3,
      (setG_ne (by omega)).trans e4, (setG_ne (by omega)).trans e5⟩) fun hA1 lf hlf st' hH ↦ ?_
  obtain ⟨T, w, hT, hstop, s13, hok, hcv, hww⟩ := be_ends hlf
  obtain ⟨hm, -, hpc⟩ := hH
  rw [hT] at hm
  rw [hstop] at hpc
  obtain ⟨-, -, ⟨σ, hS⟩, hF, h280, h282, -, h315⟩ := hA1.p
  have y2 : (BinOp.apply .mul .W64 (g 203) (g 201)).toNat = s * (n - 6) := by
    rw [h203, h201, mul_apply, BitVec.toNat_ofNat, Nat.mul_comm (n - 6) s, Nat.mod_eq_of_lt (by omega)]
  have v285 : bzG g 285 = BitVec.ofNat 64 (n - 6) := by
    rw [bzG, divG_285, hsn, y2, Nat.mul_div_cancel_left _ (by omega)]
  have r13 : (bzE.envAt X.c.k (bzG g) st.data).regions[13]? = some (b + BitVec.ofNat 64 (8 * s), 8) := by
    rw [← h315]
    rfl
  have g289 := lastS_eval (E := bzE.envAt X.c.k (bzG g) st.data) (w := w) v285 h6 B.n32
  have g282 : gOf (σLastE w) (bzE.envAt X.c.k (bzG g) st.data) 282 = BitVec.ofNat 64 (s - 1) := by
    show BinOp.apply .sub .W64 (bzG g 282) (BitVec.ofNat 64 1) = _
    rw [h282, Merge.sub_apply64]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s by omega)
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]
  have hF' : Fill b (bd n s) (s + 1) st'.data.dmem := fun i hi ↦ by
    rcases Nat.lt_or_ge i s with h | h
    · refine fill_keep hX hA1 (ws0 := [(315, 8)]) rfl hS hnb (Nat.le_refl _) hF
        (hm.sameOutside_within hA1.wf (edgeOk2_writes hok)) (fun q hq ↦ ?_) i h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inr ⟨s, Nat.le_refl _, Nat.le_refl _, rfl, r13⟩
      · exact .inl ⟨rfl, by decide⟩
    · obtain rfl : i = s := by omega
      refine fill_one hm r13 s13 ?_
      rw [g289, BitVec.toNat_ofNat, bd_last (by omega) h6, Nat.mod_eq_of_lt (by have := B.n32; omega)]
  refine kW _ st' (Px.next (B := bw) (ws := [(290, 8)]) (ro := [13]) (bd := []) (ws0 := [(315, 8)])
    (limF := [(0, 0, 2400)]) hX hA1 rfl rfl rfl (by decide) rfl hm hpc (by cases w <;> decide) hok hcv (by decide)
        (fun q hq ↦ ?_)
    (fun σ' hS' _ ↦ ⟨(bw_win hX hS' hnb (g' := gOf (σLastE w) (bzE.envAt X.c.k (bzG g) st.data)) h280 h280
        (m := st'.data)).1, (bw_win hX hS' hnb (g' := gOf (σLastE w) (bzE.envAt X.c.k (bzG g) st.data)) h280 h280).2,
      fun q hq ↦ absurd hq List.not_mem_nil⟩) fun _ _ _ _ ↦ ⟨hF', h280, g282, g289, h280⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inr (lim_in hS hnb (m := 1) (by omega) r13)
  · exact .inl List.mem_cons_self

/-- **The bounds** (1451 to 1707), after iteration 5's check. -/
theorem bounds_walk (hX : X.Ok) (hR : ∀ st', AllocAbort st' → R st') (hal : RustAllocSpec X.c.rt (X.c.S + walkFrame))
    (B : BdN X s n) (hk : X.g0 220 = BitVec.ofNat 64 5) (hA : X.At fe [] (fun _ _ ↦ True) g st)
    (kW : ∀ b g' st', X.At bw [(b, 8 * (s + 1))] (BwQ b n s) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  fe_alloc hX hal B hk hA fun _ _ _ h1 ↦ ba_step hX hR B h1 fun b g2 st2 h2 ↦
    bl_loop hX B (List.mem_singleton_self _) (fun h _ _ h3 ↦ bz_step hX B (List.mem_singleton_self _) h h3 (kW b))
      (fun h _ _ h3 ↦ be_step hX B (List.mem_singleton_self _) h h3 (kW b)) (s / 2) 0 g2 st2
      (by have := B.two; omega) (by omega) h2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
