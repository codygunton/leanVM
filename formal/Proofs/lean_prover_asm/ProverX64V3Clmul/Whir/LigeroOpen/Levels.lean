module

public import ProverX64V3Clmul.Whir.LigeroOpen.Siblings
public import ProverX64V3Clmul.Whir.LigeroOpen.Dedup
public import ProverX64V3Clmul.Whir.LigeroOpen.Halve
import ProverX64V3Clmul.Whir.LigeroOpen.Tzcnt
import ProverAsm.Commit.X64.Keep.PlanArith
import all ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels

`t643a`: to the first level. `level`: one level. `t676`: the next level, or none is left. `levels_done`: from `c643`, the rows' tokens, to `c960`, all tokens of the opening, or a refused allocation.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverAsm.Statement.Commit (cutOf cutNodes)
open ProverAsm.Model.Merkle
open ProverAsm.Whir.Rec.OpenFirst (sibToks sibToks_all)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

set_option Elab.async false
set_option linter.unusedSectionVars false

public section

local notation "Ev" => Eventually (step1 Host.exe)

theorem range_gd (ks : List Nat) : (List.range ks.length).map (gd ks) = ks := List.ext_getElem (by simp) fun i h1 h2 ↦ by rw [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem _ _ h2

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb : BitVec 64} {gc l k : Nat} {ks : List Nat} {st : MachineState} {T : List (List UInt8)}
variable (hp : Placed code k) (hv : Ok' x v) (ht : Tr x v)

/-- The head of a level with the known nodes `ks`. -/
abbrev At683 (x : Fx) (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb : BitVec 64) (k l : Nat) (T : List (List UInt8)) (ks : List Nat) : MachineState → Prop :=
  Listed x v ob gp gc lp (v.kn qb ks.length (gd ks)) k c683 (fun tp tc ts ↦ F683 v ob gp gc lp qb tp tc ts l ks.length (gd ks)) T
/-- The end of a level with the known nodes `ks'` of the next one. -/
abbrev At676 (x : Fx) (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb : BitVec 64) (k l : Nat) (T : List (List UInt8)) (ks' : List Nat) : MachineState → Prop :=
  Listed x v ob gp gc lp (v.kn qb ks'.length (gd ks')) k c676 (fun tp tc ts ↦ F676 v ob gp gc lp qb tp tc ts l ks'.length (osLev v ob gp gc lp (v.kn qb ks'.length (gd ks')) tp tc ts) ks'.length) T

include hp hv ht

/-- **One level.** -/
theorem level {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hgr : GrowVecsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (hk : Known v.a.qs l ks) (hl : l < v.a.N) (hT : T.length + ks.length < 2 ^ 50) (h : At683 x v ob gp gc lp qb k l T ks st) :
    Ev (fun st' ↦ At676 x v ob gp gc lp qb k l (openLevel v.node (T, ks) l).1 (openLevel v.node (T, ks) l).2 st' ∨ Runtime.AllocAbort st') st := by
  refine (sibs hp hv ht hk hl hmal hgr hSr hT h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨tp, tc, ts, g1, hts, h1⟩ | h1
  · refine (dedup hp hv (known_some hk hv.nq0) h1).bind fun st2 ⟨w, G, g2, hd, h2⟩ ↦ (halve hp hv h2).mono fun st3 ⟨g3, h3⟩ ↦ .inl ?_
    have hks := hd.kept
    rw [range_gd] at hks
    have f := h3.p
    have hlen : (openLevel v.node (T, ks) l).2.length = w := by
      show ((dedupByKey (· >>> 1) ks).map (· >>> 1)).length = w
      rw [← hks]; simp
    have hget : ∀ j < w, gd (openLevel v.node (T, ks) l).2 j = hvd G w j := fun j hj ↦ by
      show ((dedupByKey (· >>> 1) ks).map (· >>> 1)).getD j 0 = _
      rw [← hks, List.getD_eq_getElem _ _ (by simpa using hj)]
      simp [hvd, hj]
    refine ⟨tp, tc, ts, g3, by rw [hts, sibToks_all]; rfl, ?_⟩
    rw [hlen]
    refine HAt.perm h3 (fun c ↦ by rw [blks_kn (K' := w) (G' := gd (openLevel v.node (T, ks) l).2)]) fun _ ↦ ?_
    exact { toLd := { f.toLd with blk := kn_less f.blk f.hw hget }, g61 := f.g61, h0 := f.h0, hw := Nat.le_refl _ }
  · exact .done _ (.inr h1)

/-- **The next level, or the tokens' end.** -/
theorem t676 (hl : l < v.a.N) (h : At676 x v ob gp gc lp qb k l T ks st) :
    Ev (fun st' ↦ (l + 1 < v.a.N ∧ At683 x v ob gp gc lp qb k (l + 1) T ks st') ∨ (l + 1 = v.a.N ∧ ∃ tp tc ts g', ts.map (·.2) = T ∧
      HAt x k c960 (blks (listO tp tc ts :: (toksO ts ++ .any (qb, 8 * v.nq) :: (v.locs lp ++ osG v ob gp gc)))) (Tk v ob gp gc lp (.any (qb, 8 * v.nq)) tp tc ts) g' st')) st := by
  obtain ⟨tp, tc, ts, g, hts, h⟩ := h
  have f := h.p
  have hN := ht.dim.2
  have e1 : (Sym.bin .add .W64 (.var 53) (.lit 1)).eval (c676.envAt k g st.data) = BitVec.ofNat 64 (l + 1) := nv_add (gv f.g53) (nv_lit 1)
  have q := nv_eq (E := c676.envAt k g st.data) e1 (gv f.g48) (by omega) (by omega)
  refine h.at2.walk hp w676 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl2 ↦ .done _ (.inr ?_), fun st1 hl2 ↦ .done _ (.inl ?_), trivial⟩
  · have hlist : blks (osLev v ob gp gc lp (v.kn qb ks.length (gd ks)) tp tc ts) = blks (listO tp tc ts :: (toksO ts ++ .any (qb, 8 * v.nq) :: (v.locs lp ++ osG v ob gp gc))) := by simp [osLev, osR, blks, Vw.kn, Obj.nums, Obj.any]
    refine ⟨isT q hl2.2.1.1, tp, tc, ts, gOf [] (c676.envAt k g st.data), hts, ?_⟩
    have h2 := h.to hv.ok (P' := Tk v ob gp gc lp (.any (qb, 8 * v.nq)) tp tc ts) (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl2 e676e fun _ hs ↦ ?_
    · rw [hlist] at h2
      exact h2
    · have hb := f.blk.still hs
      refine { toLo := f.toLo, g38 := f.g38, g40 := f.g40, g41 := f.g41, g42 := f.g42, blk := ⟨hlist ▸ hb.nd, fun o ho ↦ ?_⟩ }
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hb.all _ (by simp [osLev])
      · rcases List.mem_append.mp ho with ho | ho
        · exact hb.all _ (by simp [osLev, osR, ho])
        · rcases List.mem_cons.mp ho with rfl | ho
          · trivial
          · exact hb.all _ (by simp only [osLev, osR, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (by simpa using ho))))
  · have c := isF q hl2.2.1.1
    refine ⟨by omega, tp, tc, ts, _, hts, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl2 e676 fun _ hs ↦ ?_⟩
    exact { toLv := f.toLv.keep fun j hj _ ↦ ChunkWalk.gOf_low (N := 53) (by decide) _ hj
            toLi := { g40 := f.g40, g41 := f.g41, g42 := f.g42, g53 := e1 }
            blk := f.blk.still hs, le := f.le, g54 := f.g61 }

/-- **The levels from `l` on.** -/
theorem levels_from {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hgr : GrowVecsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) : ∀ (n l : Nat) (st : MachineState), v.a.N - l ≤ n → l < v.a.N → At683 x v ob gp gc lp qb k l (v.acc l).1 (v.acc l).2 st →
    Ev (fun st' ↦ (∃ tp tc ts g', ts.map (·.2) = (v.acc v.a.N).1 ∧
      HAt x k c960 (blks (listO tp tc ts :: (toksO ts ++ .any (qb, 8 * v.nq) :: (v.locs lp ++ osG v ob gp gc)))) (Tk v ob gp gc lp (.any (qb, 8 * v.nq)) tp tc ts) g' st') ∨ Runtime.AllocAbort st') st
  | 0, l, st, hn, hl, h => by omega
  | n + 1, l, st, hn, hl, h => by
    have hN := ht.dim.2
    have hq := hv.nq38
    have hkl := known_le (known_acc (v := v) l)
    have hT : (v.acc l).1.length + (v.acc l).2.length < 2 ^ 50 := by
      have h1 := (acc_len ht.rows ht.len l).2.2.1
      have h2 : v.nq * (l + 1) ≤ v.nq * 56 := Nat.mul_le_mul_left _ (by omega)
      omega
    refine (level hp hv ht hmal hgr hSr (known_acc l) hl hT h).bind fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · rw [show openLevel v.node ((v.acc l).1, (v.acc l).2) l = v.acc (l + 1) from (Vw.acc_succ v l).symm] at h1
      refine (t676 hp hv ht hl h1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨hl2, h2⟩ | ⟨e, h2⟩
      · exact levels_from hmal hgr hSr n (l + 1) st2 (by omega) hl2 h2
      · exact .done _ (.inl (e ▸ h2))
    · exact .done _ (.inr h1)

/-- **To the first level.** -/
theorem t643a {tp : BitVec 64} {ts : List (BitVec 64 × List UInt8)} {g : Nat → BitVec 64}
    (h : HAt x k c643 (blks (listO tp v.once.length ts :: (toksO ts ++ v.onceO qb :: (v.locs lp ++ osG v ob gp gc)))) (F643 v ob gp gc lp qb tp ts) g st) : Ev (At683 x v ob gp gc lp qb k 0 (v.acc 0).1 (v.acc 0).2) st := by
  have f := h.p
  have hN := ht.dim
  obtain ⟨-, -, hn, hcn, h56⟩ := ht.counts hv.nq0
  have hn2 : v.ps.length < 2 ^ 38 := by rw [hn]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (ht.counts hv.nq0).2.1) hv.few
  have hc := cut_sizes v.a.N
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = Host.addrOf (k + 643) := h.at2.pc
  have hctz : (Sym.un .ctz .W64 (.var 43)).eval (c643.envAt k g d) = BitVec.ofNat 64 v.a.N := by
    show UnOp.apply .ctz .W64 ((Sym.var 43).eval (c643.envAt k g d)) = _
    rw [gv f.g43]
    exact ProverAsm.Commit.X64.Keep.ctz_pow (by omega)
  have q := nv_eq (E := c643.envAt k g d) hctz (nv_lit 0) (by omega) (by decide)
  have e2 : (Sym.bin .add .W64 (.var 43) (.var 43)).eval (c643.envAt k g d) = BitVec.ofNat 64 (2 * 2 ^ v.a.N) := (nv_add (gv f.g43) (gv f.g43)).trans (by rw [Nat.two_mul])
  refine (step_tz (placed_infix hp code643) h.at2.wf h.at2.m read643).bind fun st1 ⟨hpc1, hm1⟩ ↦ ?_
  refine walk_then hp w644 h.at2.wf ⟨trivial, trivial, trivial⟩ hpc1 hm1 ⟨fun st2 hl ↦ absurd (isT q hl.2.1.1) (by omega), fun st2 hl ↦ .done _ ?_, trivial⟩
  have hle : ts.length ≤ v.once.length := by rw [← List.length_map (f := (·.2)), f.toks, List.length_map]
  refine ⟨tp, v.once.length, ts, _, f.toks, h.to hv.ok (B := c683) (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e644 fun _ hs ↦ ?_⟩
  exact { toGh := f.toGh.keep fun j hj ↦ ChunkWalk.gOf_low (N := 30) (by decide) _ hj
          g30 := f.g30, g32 := f.g32, g33 := f.g33, g34 := f.g34, g35 := f.g35, g45 := f.g45, g36 := f.g36, g37 := f.g37, g43 := f.g43, g44 := f.g44, g38 := f.g38, g46 := f.g46, g47 := f.g47, g48 := hctz
          g49 := by show BinOp.apply .sub .W64 (BitVec.ofNat 64 18446744073709551608) (g 38) = _; rw [ChunkWalk.sub64, f.g38]; rfl
          g50 := (nv_shrv e2 (gv f.g28) (by omega) (by omega)).trans (by rw [Nat.shiftRight_eq_div_pow])
          g51 := e2, g52 := (nv_add (gv f.g44) (gv f.g44)).trans (by rw [Nat.two_mul])
          g40 := f.g40, g41 := f.g41, g42 := f.g42, g53 := rfl, blk := f.blk.still hs, le := hle, g54 := f.g39 }

/-- **From the rows' tokens to all tokens of the opening**, or a refused allocation. -/
theorem levels_done {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hgr : GrowVecsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) {tp : BitVec 64} {ts : List (BitVec 64 × List UInt8)} {g : Nat → BitVec 64}
    (h : HAt x k c643 (blks (listO tp v.once.length ts :: (toksO ts ++ v.onceO qb :: (v.locs lp ++ osG v ob gp gc)))) (F643 v ob gp gc lp qb tp ts) g st) :
    Ev (fun st' ↦ (∃ tp tc ts g', HAt x k c960 (blks (listO tp tc ts :: (toksO ts ++ .any (qb, 8 * v.nq) :: (v.locs lp ++ osG v ob gp gc)))) (F960 v ob gp gc lp qb tp tc ts) g' st') ∨ Runtime.AllocAbort st') st := by
  refine (t643a hp hv ht h).bind fun st1 h1 ↦ (levels_from hp hv ht hmal hgr hSr _ 0 st1 (Nat.le_refl _) ht.dim.1 h1).mono fun st2 h2 ↦ h2.imp_left fun ⟨tp, tc, ts, g', hts, h2⟩ ↦ ⟨tp, tc, ts, g', h2.imp fun f ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := acc_len ht.rows ht.len v.a.N
  have h0 := known_some (known_once (v := v)) hv.nq0
  have hq := hv.nq38
  have hN := ht.dim.2
  have hfl : ts.flatMap (·.2) = (v.acc v.a.N).1.flatten := by rw [← hts, List.flatMap_def]
  refine { toTk := f, some := ⟨fun e ↦ ?_, fun t ht ↦ a1 _ (hts ▸ List.mem_map_of_mem ht)⟩, few := ?_, opening := ?_ }
  · rw [e] at hts
    have : (v.acc v.a.N).1.length = 0 := by rw [← hts]; rfl
    omega
  · rw [hfl]
    have : v.nq * (384 + 32 * v.a.N) ≤ v.nq * 2176 := Nat.mul_le_mul_left _ (by omega)
    exact Nat.lt_of_le_of_lt (Nat.le_trans a4 this) (by omega)
  · rw [← opening_all ht, ← hts, List.flatMap_def, List.map_reverse]

end

end

#guard_axioms levels_done

end ProverX64V3Clmul.Whir.LigeroOpen
