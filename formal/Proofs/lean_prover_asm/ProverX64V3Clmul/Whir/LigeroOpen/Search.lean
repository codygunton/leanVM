module

public import ProverX64V3Clmul.Whir.LigeroOpen.LevelEdges
public import ProverX64V3Clmul.Whir.LigeroOpen.LevelFacts
public import ProverX64V3Clmul.Whir.LigeroOpen.Rows
import ProverAsm.Whir.Rec.OpenFirst.PathLoop
import ProverAsm.Whir.Rec.OpenFirst.PathLevel
import all ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels: where a sibling's digest is

- `t683`: the level's numbers. `t721`: a node is done. `t725`, `t737`: the search of a node's sibling among the known nodes; `t747`: it is one of them, or it is in the tree, or its group is searched (`t761`), and `t782` its place in the
  local tree.
- `sib`: all of it, from a node's turn to its end or to `c793`, where the digest's place is known (`Src`).
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has)
open ProverAsm.Statement.Commit (cutOf cutNodes)
open ProverAsm.Model.Merkle
open ProverAsm.Whir.Rec.OpenFirst (search_any dist_eval mask_word mask_eval xor_lt)

set_option Elab.async false
set_option linter.unusedSectionVars false

public section

local notation "Ev" => Eventually (step1 Host.exe)

section
variable [Kraken.Labels] {E : Env} {a b : Sym} {m n : Nat}

theorem nv_xor (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) : (Sym.bin .xor .W64 a b).eval E = BitVec.ofNat 64 (m ^^^ n) := by
  show BinOp.apply .xor .W64 (a.eval E) (b.eval E) = _
  rw [ChunkWalk.xor64, ha, hb]
  apply BitVec.eq_of_toNat_eq
  simp

/-- `jbe`: not above. -/
theorem ja_or (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval E = decide (m ≤ n) := by
  show ((SBool.cmp .ult .W64 a b).eval E || (SBool.cmp .eq .W64 a b).eval E) = _
  rw [nv_lt ha hb hm hn, nv_eq ha hb hm hn, ← Bool.decide_or]
  exact decide_eq_decide.mpr (by omega)

/-- A number tested for zero. -/
theorem nv_z (ha : a.eval E = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval E = decide (m = 0) := by
  rw [ev0, ha, decide_eq_decide]
  refine ⟨fun e ↦ ?_, fun e ↦ by rw [e]; rfl⟩
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at this
  exact this

end

theorem known_lt {v : Vw} {l : Nat} {ks : List Nat} {x : Fx} [Kraken.Labels] (ht : Tr x v) (hk : Known v.a.qs l ks) : ∀ i < ks.length, gd ks i < 2 ^ 56 := fun i hi ↦ by
  have hm : gd ks i ∈ ks := by unfold gd; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨q, hq, e⟩ := (hk.2 _).mp hm
  rw [← e, Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le (ht.rows q hq) (Nat.pow_le_pow_right (by decide) ht.dim.2))

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc l k i y b z : Nat} {ts : List (BitVec 64 × List UInt8)} {ks : List Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (hp : Placed code k) (hv : Ok' x v) (ht : Tr x v) (hk : Known v.a.qs l ks) (hl : l < v.a.N)

local notation "Os" => osLev v ob gp gc lp (v.kn qb ks.length (gd ks)) tp tc ts
local notation "At" => HAt x k

include hp hv ht hk hl

/-- **The level's numbers are made.** -/
theorem t683 (h : At c683 (blks Os) (F683 v ob gp gc lp qb tp tc ts l ks.length (gd ks)) g st) : Ev (fun st' ↦ ∃ g', At c725 (blks Os) (FLev v ob gp gc lp qb tp tc ts l ks.length Os 0) g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, -⟩ := kn_size hv h.hp f.blk kn_mem
  have hK := known_some hk hv.nq0
  obtain ⟨-, -, hn, -, hN⟩ := ht.counts hv.nq0
  have hfew := hv.few
  have hn2 : v.ps.length < 2 ^ 38 := by rw [hn]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (ht.counts hv.nq0).2.1) hfew
  have hl64 : l < 64 := by have := ht.dim.2; omega
  have hc := cut_sizes v.a.N
  have q := nv_z (E := c683.envAt k g st.data) (gv f.g54) (by omega)
  have hsh : ∀ m, m >>> l = m / 2 ^ l := fun m ↦ Nat.shiftRight_eq_div_pow m l
  have hw : l < cutOf v.a.N → wS.eval (c683.envAt k g st.data) = BitVec.ofNat 64 (cutOf v.a.N - l) := fun h ↦ dist_eval (gv f.g28) (gv f.g53) (by omega) h
  refine h.at2.walk hp w683 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ absurd (isT q hl.2.1.1) (by omega), fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F725.good hv) hv.F hl e683 fun _ hs ↦ ?_⟩, trivial⟩
  exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj
          toTu := {
            g54 := f.g54
            g55 := fun h ↦ mask_word (hw h) (by omega)
            g56 := fun h ↦ (nv_sub (gv f.g50) (nv_shrv (gv f.g51) (gv f.g53) (by omega) hl64) (by rw [hsh]; exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (Nat.two_pow_pos _))).trans (by rw [hsh])
            g57 := (nv_sub (gv f.g52) (nv_shrv (gv f.g52) (gv f.g53) (by omega) hl64) (by rw [hsh]; exact Nat.div_le_self _ _)).trans (by rw [hsh])
            g58 := gp8 f.g38 (gv f.g54)
            g59 := hw
            g68 := (nv_mul (gv f.g54) 8).trans (by rw [Nat.mul_comm]) }
          hi := hK, g60 := f.g38.trans (at8_zero _) }

omit hk hl ht in
/-- **A node is done**: the next one is, or none is left. -/
theorem t721 (h : At c721 (blks Os) (FLev v ob gp gc lp qb tp tc ts l ks.length Os i) g st) :
    Ev (fun st' ↦ (i + 1 < ks.length ∧ ∃ g', At c725 (blks Os) (FLev v ob gp gc lp qb tp tc ts l ks.length Os (i + 1)) g' st') ∨ (i + 1 = ks.length ∧ ∃ g', At c811 (blks Os) (FD v ob gp gc lp qb tp tc ts l ks.length Os) g' st')) st := by
  have f := h.p
  obtain ⟨z1, z2, z3, -⟩ := kn_size hv h.hp f.blk kn_mem
  have hi := f.hi
  have g60' : (Sym.bin .add .W64 (.lit 8) (.var 60)).eval (c721.envAt k g st.data) = at8 qb (i + 1) := (gq' f.g60).trans (by rw [show 8 + 8 * i = 8 * (i + 1) by omega])
  have q := addr_eq (E := c721.envAt k g st.data) (b := .var 58) g60' f.g58 (by omega) (by omega)
  refine h.at2.walk hp w721 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inr ?_), fun st1 hl ↦ .done _ (.inl ?_), trivial⟩
  · have e := isT q hl.2.1.1
    exact ⟨by omega, _, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e721e fun _ hs ↦ { toLd := f.toLd.still hs fun _ _ ↦ rfl, g54 := f.g54, g68 := f.g68 }⟩
  · have e := isF q hl.2.1.1
    have hi' : i + 1 < ks.length := by omega
    exact ⟨hi', _, h.to hv.ok (F725.good hv) hv.F hl e721 fun _ hs ↦
      { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, toTu := f.toTu.keep fun j _ hj ↦ hj.elim (fun hj ↦ ChunkWalk.gOf_low (N := 60) (by decide) _ hj) fun e ↦ by rw [e]; rfl, hi := hi', g60 := g60' }⟩

omit hl in
/-- **The sibling's search begins.** -/
theorem t725 (h : At c725 (blks Os) (FLev v ob gp gc lp qb tp tc ts l ks.length Os i) g st) :
    Ev (fun st' ↦ (∃ g', At c737 (blks Os) (F737 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i (gd ks i ^^^ 1) 0 ks.length) g' st') ∨ ∃ g', At c747 (blks Os) (F747 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i (gd ks i ^^^ 1) 0 1) g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have hi := f.hi
  have hy : yS.eval (c725.envAt k g st.data) = BitVec.ofNat 64 (gd ks i ^^^ 1) := nv_xor (readN rfl f.g60 z4 hi) (nv_lit 1)
  have q := nv_eq (E := c725.envAt k g st.data) (gv f.g54) (nv_lit 1) (by omega) (by decide)
  have hlo : ∀ j < 61, gOf s725 (c725.envAt k g st.data) j = g j := fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj
  have hlo' : ∀ j < 61, gOf s725o (c725.envAt k g st.data) j = g j := fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj
  refine h.at2.walk hp w725 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have e := isT (nv_not q) hl.2.1.1
    exact ⟨_, h.to hv.ok (F737.good hv) hv.F hl e725 fun _ hs ↦
      { toFLev := f.still hs hlo rfl, g61 := hy, g62 := rfl, hb := by omega, win := fun j hj _ ↦ ⟨Nat.zero_le _, by omega⟩, hz := by omega, g63 := f.g54
        g70 := (gp8 f.g38 (nv_add (nv_shrv (gv f.g54) (nv_lit 1) (by omega) (by decide)) (nv_lit 0))).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]) }⟩
  · have e := Decidable.not_not.mp (isF (nv_not q) hl.2.1.1)
    exact ⟨_, h.to hv.ok (F747.good hv) hv.F hl e725o fun _ hs ↦
      { toFLev := f.still hs hlo' rfl, g61 := hy, g62 := rfl, hb := by omega, win := fun j hj _ ↦ ⟨Nat.zero_le _, by omega⟩, g70 := f.g38.trans (at8_zero _) }⟩

omit hl in
/-- **A step of the sibling's search.** -/
theorem t737 (hy : y < 2 ^ 64) (h : At c737 (blks Os) (F737 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i y b z) g st) :
    Ev (fun st' ↦ (∃ b' z' g', z' < z ∧ At c737 (blks Os) (F737 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i y b' z') g' st') ∨ ∃ b' g', At c747 (blks Os) (F747 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i y b' 1) g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have hz := f.hz
  have hb := f.hb
  have hm : b + z / 2 < ks.length := by omega
  have l4 := readN (A := c737) (g := g) (st := st) (k := k) (r := 4) (sz := 8) rfl f.g70 z4 hm
  have hh : (half (.var 63)).eval (c737.envAt k g st.data) = BitVec.ofNat 64 (z / 2) := (nv_shrv (gv f.g63) (nv_lit 1) (by omega) (by decide)).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one])
  have hl' : lfT.eval (c737.envAt k g st.data) = BitVec.ofNat 64 (z - z / 2) := nv_sub (gv f.g63) hh (by omega)
  have hbs : (bsT (.var 61)).eval (c737.envAt k g st.data) = BitVec.ofNat 64 (if y < gd ks (b + z / 2) then b else b + z / 2) :=
    nv_ite (nv_ja l4 (gv f.g61) (z4.lt hm) hy) (gv f.g62) ((nv_add hh (gv f.g62)).trans (by rw [Nat.add_comm]))
  obtain ⟨n1, n2⟩ := search_any (X := gd ks) (x := y) (known_mono hk) hz hb f.win
  have q := nv_ja hl' (nv_lit 1) (by omega) (by decide)
  refine h.at2.walk hp w737 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have h1 := isT q hl.2.1.1
    refine ⟨if y < gd ks (b + z / 2) then b else b + z / 2, z - z / 2, _, by omega, h.to hv.ok (F737.good hv) hv.F hl e737 fun _ hs ↦ ?_⟩
    exact { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := f.g61, g62 := hbs, hb := n1, win := n2, hz := by omega, g63 := hl'
            g70 := (gp8 f.g38 (nv_add (nv_shrv hl' (nv_lit 1) (by omega) (by decide)) hbs)).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]) }
  · have h1 := isF q hl.2.1.1
    have e1 : z - z / 2 = 1 := by omega
    rw [e1] at n1 n2
    refine ⟨if y < gd ks (b + z / 2) then b else b + z / 2, _, h.to hv.ok (F747.good hv) hv.F hl e737e fun _ hs ↦ ?_⟩
    exact { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := f.g61, g62 := hbs, hb := n1, win := n2, g70 := gp8 f.g38 hbs }

/-- **The search's end**: the sibling is known; or it is in the tree; or its group is searched. -/
theorem t747 (h : At c747 (blks Os) (F747 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i (gd ks i ^^^ 1) b 1) g st) :
    Ev (fun st' ↦ (gd ks i ^^^ 1 ∈ ks ∧ ∃ g', At c721 (blks Os) (FLev v ob gp gc lp qb tp tc ts l ks.length Os i) g' st') ∨ (gd ks i ^^^ 1 ∉ ks ∧
      ((∃ m bp g', Src x v lp bp m (v.node l (gd ks i ^^^ 1)) ∧ At c793 (blks Os) (F793 v ob gp gc lp qb tp tc ts l ks.length Os i m bp) g' st') ∨
        (∃ g', At c761 (blks Os) (F761 v ob gp gc lp qb tp tc ts l ks.length Os i (gd ks i ^^^ 1) 0 v.gs.length) g' st') ∨
        (∃ g', At c782 (blks Os) (F782 v ob gp gc lp qb tp tc ts l ks.length Os i (gd ks i ^^^ 1) 0 1) g' st')))) st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have hi := f.hi
  have hb : b < ks.length := f.hb
  have hy : gd ks i ^^^ 1 < 2 ^ 56 := xor_lt (known_lt ht hk i hi) (by decide)
  have l4 := readN (A := c747) (g := g) (st := st) (k := k) (r := 4) (sz := 8) rfl (i := b) (f.g70.trans rfl) z4 hb
  have hc := cut_sizes v.a.N
  have hl56 := ht.dim.2
  obtain ⟨c1, c2, c3, c4, hN⟩ := ht.counts hv.nq0
  have hg := f.blk.all _ (grp_mem (v := v) (gp := gp) (gc := gc))
  have q := nv_eq (E := c747.envAt k g st.data) l4 (gv f.g61) (z4.lt hb) (by omega)
  have q2 := ja_or (E := c747.envAt k g st.data) (gv f.g28) (gv f.g53) (by omega) (by omega)
  have q1 := nv_eq (E := c747.envAt k g st.data) (gv f.g35) (nv_lit 1) (by omega) (by decide)
  have q0 := nv_z (E := c747.envAt k g st.data) (gv f.g35) (by omega)
  have hnot : ¬ gd ks b = gd ks i ^^^ 1 → gd ks i ^^^ 1 ∉ ks := fun hne hm ↦ by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    have e' : gd ks j = gd ks i ^^^ 1 := by unfold gd at *; rw [List.getD_eq_getElem _ _ hj]; exact e
    have := f.win j hj e'
    obtain rfl : j = b := by omega
    exact hne e'
  have hsrc : cutOf v.a.N ≤ l → 2 * 2 ^ v.a.N / 2 ^ cutOf v.a.N - 2 * 2 ^ v.a.N / 2 ^ l + (gd ks i ^^^ 1) < v.cnt ∧ Src x v lp v.a.b.nodes (2 * 2 ^ v.a.N / 2 ^ cutOf v.a.N - 2 * 2 ^ v.a.N / 2 ^ l + (gd ks i ^^^ 1)) (v.node l (gd ks i ^^^ 1)) := fun hcl ↦ by
    have hm : gd ks i ∈ ks := by unfold gd; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    obtain ⟨p, hp, e⟩ := (hk.2 _).mp hm
    have := tree_dig ht hl hcl hp
    rw [e] at this
    exact ⟨this.1, .inl ⟨rfl, this⟩⟩
  have hcnt : v.cnt < 2 ^ 64 := by
    show (cutNodes _ _ _).length < _
    rw [c4]
    have : 2 ^ (v.a.N + 1 - cutOf v.a.N) ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hix : cutOf v.a.N ≤ l → (Sym.bin .add .W64 (.var 56) (.var 61)).eval (c747.envAt k g st.data) = BitVec.ofNat 64 (2 * 2 ^ v.a.N / 2 ^ cutOf v.a.N - 2 * 2 ^ v.a.N / 2 ^ l + (gd ks i ^^^ 1)) := fun hcl ↦ nv_add (gv (f.g56 hcl)) (gv f.g61)
  have hgr : l < cutOf v.a.N → (Sym.bin .shr .W64 (.var 61) (.var 59)).eval (c747.envAt k g st.data) = BitVec.ofNat 64 ((gd ks i ^^^ 1) / 2 ^ (cutOf v.a.N - l)) := fun hlc ↦
    (nv_shrv (gv f.g61) (gv (f.g59 hlc)) (by omega) (by omega)).trans (by rw [Nat.shiftRight_eq_div_pow])
  refine h.at2.walk hp w747 (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ ?_, fun st1 hl ↦ .done _ (.inr ?_), fun st1 hl ↦ .done _ (.inr ?_), fun st1 hl ↦ ?_, fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have e := isT q hl.2.1.1
    refine ⟨?_, _, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e747 fun _ hs ↦ f.toFLev.still hs (fun _ _ ↦ rfl) rfl⟩
    rw [← e]; unfold gd; rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem hb
  · have hcl := isT q2 hl.2.1.2.1
    exact absurd (isT (nv_not (nv_lt (hix hcl) (gv f.g47) (by have := (hsrc hcl).1; omega) hcnt)) hl.2.1.1) (fun h ↦ h (hsrc hcl).1)
  · have hcl := isT q2 hl.2.1.2.1
    refine ⟨hnot (isF q hl.2.1.2.2.1), .inl ⟨_, _, _, (hsrc hcl).2, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e747t fun _ hs ↦ ?_⟩⟩
    exact { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g65 := hix hcl, g66 := f.g46 }
  · have hlc : l < cutOf v.a.N := Nat.lt_of_not_le (isF q2 hl.2.1.2.1)
    have e1 := isT q1 hl.2.1.1
    refine ⟨hnot (isF q hl.2.1.2.2.1), .inr (.inr ⟨_, h.to hv.ok (F782.good hv grp_mem) hv.F hl e747o fun _ hs ↦ ?_⟩)⟩
    exact { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, hl := hlc, g61 := f.g61, g62 := rfl, g64 := hgr hlc, hb := by omega, win := fun j hj _ ↦ ⟨Nat.zero_le _, by omega⟩, g70 := f.g34.trans (at8_zero _) }
  · exact absurd (isT q0 hl.2.1.1) (by omega)
  · have hlc : l < cutOf v.a.N := Nat.lt_of_not_le (isF q2 hl.2.1.2.2.1)
    have e1 := isF q1 hl.2.1.2.1
    refine ⟨hnot (isF q hl.2.1.2.2.2.1), .inr (.inl ⟨_, h.to hv.ok (F761.good hv grp_mem) hv.F hl e747l fun _ hs ↦ ?_⟩)⟩
    exact { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, hl := hlc, g61 := f.g61, g62 := rfl, g64 := hgr hlc, hb := by omega, win := fun j hj _ ↦ ⟨Nat.zero_le _, by omega⟩
            hz := by omega, g63 := f.g35
            g70 := (gp8 f.g34 (nv_add (nv_shrv (gv f.g35) (nv_lit 1) (by omega) (by decide)) (nv_lit 0))).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]) }

omit ht hk hl in
/-- **A step of the group's search.** -/
theorem t761 (hy : y < 2 ^ 64) (h : At c761 (blks Os) (F761 v ob gp gc lp qb tp tc ts l ks.length Os i y b z) g st) :
    Ev (fun st' ↦ (∃ b' z' g', z' < z ∧ At c761 (blks Os) (F761 v ob gp gc lp qb tp tc ts l ks.length Os i y b' z') g' st') ∨ ∃ b' g', At c782 (blks Os) (F782 v ob gp gc lp qb tp tc ts l ks.length Os i y b' 1) g' st') st := by
  have f := h.p
  have hg := (f.blk.all _ (grp_mem (v := v) (gp := gp) (gc := gc))).2
  have hg : Has v.gs.length (gd v.gs) gp st.data := hg
  have hz := f.hz
  have hb := f.hb
  have hm : b + z / 2 < v.gs.length := by omega
  have hgl := (h.hp.size (mem_blks (grp_mem (v := v) (gp := gp) (gc := gc) (ob := ob) (lp := lp) (qo := v.kn qb ks.length (gd ks)) (tp := tp) (tc := tc) (ts := ts)))).2.1
  have hgl : 8 * gc < 2 ^ 63 := hgl
  have hgc : 8 * v.gs.length ≤ 8 * gc := (f.blk.all _ (grp_mem (v := v) (gp := gp) (gc := gc))).1
  have hq : y / 2 ^ (cutOf v.a.N - l) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hy
  have l4 := readN (A := c761) (g := g) (st := st) (k := k) (r := 4) (sz := 8) rfl f.g70 hg hm
  have hh : (half (.var 63)).eval (c761.envAt k g st.data) = BitVec.ofNat 64 (z / 2) := (nv_shrv (gv f.g63) (nv_lit 1) (by omega) (by decide)).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one])
  have hl' : lfT.eval (c761.envAt k g st.data) = BitVec.ofNat 64 (z - z / 2) := nv_sub (gv f.g63) hh (by omega)
  generalize hY : y / 2 ^ (cutOf v.a.N - l) = Y at hq
  have hbs : (bsT (.var 64)).eval (c761.envAt k g st.data) = BitVec.ofNat 64 (if Y < gd v.gs (b + z / 2) then b else b + z / 2) :=
    nv_ite (nv_ja l4 (gv (hY ▸ f.g64)) (hg.lt hm) hq) (gv f.g62) ((nv_add hh (gv f.g62)).trans (by rw [Nat.add_comm]))
  have mono : ∀ i j, i < j → j < v.gs.length → gd v.gs i < gd v.gs j := fun i j hij hj ↦ by
    unfold gd
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
    exact List.pairwise_iff_getElem.mp (CutTree.groups_sorted v.tree v.a.qs) i j (show i < v.gs.length by omega) hj hij
  obtain ⟨n1, n2⟩ := search_any (X := gd v.gs) (x := Y) mono hz hb (hY ▸ f.win)
  have q := nv_ja hl' (nv_lit 1) (by omega) (by decide)
  refine h.at2.walk hp w761 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have h1 := isT q hl.2.1.1
    refine ⟨if Y < gd v.gs (b + z / 2) then b else b + z / 2, z - z / 2, _, by omega, h.to hv.ok (F761.good hv grp_mem) hv.F hl e761 fun _ hs ↦ ?_⟩
    exact { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, hl := f.hl, g61 := f.g61, g62 := hbs, g64 := f.g64, hb := n1, win := hY ▸ n2, hz := by omega, g63 := hl'
            g70 := (gp8 f.g34 (nv_add (nv_shrv hl' (nv_lit 1) (by omega) (by decide)) hbs)).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]) }
  · have h1 := isF q hl.2.1.1
    have e1 : z - z / 2 = 1 := by omega
    rw [e1] at n1 n2
    refine ⟨if Y < gd v.gs (b + z / 2) then b else b + z / 2, _, h.to hv.ok (F782.good hv grp_mem) hv.F hl e761e fun _ hs ↦ ?_⟩
    exact { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, hl := f.hl, g61 := f.g61, g62 := hbs, g64 := f.g64, hb := n1, win := hY ▸ n2, g70 := gp8 f.g34 hbs }

/-- **The group is found**: the digest is in the local tree. -/
theorem t782 (h : At c782 (blks Os) (F782 v ob gp gc lp qb tp tc ts l ks.length Os i (gd ks i ^^^ 1) b 1) g st) :
    Ev (fun st' ↦ ∃ m bp g', Src x v lp bp m (v.node l (gd ks i ^^^ 1)) ∧ At c793 (blks Os) (F793 v ob gp gc lp qb tp tc ts l ks.length Os i m bp) g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have hi := f.hi
  have hlc := f.hl
  have hg : Has v.gs.length (gd v.gs) gp st.data := (f.blk.all _ (grp_mem (v := v) (gp := gp) (gc := gc))).2
  have hb : b < v.gs.length := f.hb
  have hy : gd ks i ^^^ 1 < 2 ^ 56 := xor_lt (known_lt ht hk i hi) (by decide)
  have hc := cut_sizes v.a.N
  obtain ⟨c1, c2, c3, c4, hN⟩ := ht.counts hv.nq0
  have hfew := hv.few
  have hn2 : v.ps.length < 2 ^ 38 := by rw [c3]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ c2) hfew
  have hm : gd ks i ∈ ks := by unfold gd; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨p, hpq, e⟩ := (hk.2 _).mp hm
  obtain ⟨j, j1, j2, j3⟩ := loc_dig ht hlc hpq
  rw [e] at j2 j3
  obtain rfl : j = b := by have := f.win j j1 j2; omega
  have hL : (v.locO lp v.lc).P st.data.dmem := f.blk.all _ (List.mem_cons_of_mem _ (loc_mem (by omega)))
  have hix := (j3 lp _ hL).1
  have hlc2 : v.lc ≤ 2 * v.ps.length := by unfold Vw.lc flatStart; split; exacts [Nat.zero_le _, Nat.sub_le _ _]
  have hdl : (gd ks i ^^^ 1) / 2 ^ (cutOf v.a.N - l) ≤ gd ks i ^^^ 1 := Nat.div_le_self _ _
  have l4 := readN (A := c782) (g := g) (st := st) (k := k) (r := 4) (sz := 8) rfl (i := j) (f.g70.trans rfl) hg hb
  have q := nv_eq (E := c782.envAt k g st.data) l4 (gv f.g64) (hg.lt hb) (by omega)
  have ix : ixS.eval (c782.envAt k g st.data) = BitVec.ofNat 64 (j * 2 ^ (cutOf v.a.N - l) + (2 * v.ps.length - 2 * v.ps.length / 2 ^ l + (gd ks i ^^^ 1) % 2 ^ (cutOf v.a.N - l))) :=
    nv_add (nv_shlv (gv f.g62) (gv (f.g59 hlc)) (by omega)) (nv_add (gv f.g57) (mask_eval (gv (f.g55 hlc)) (gv f.g61) (by omega) (by omega)))
  have q2 := nv_lt ix (gv f.g37) (by omega) (by omega)
  refine h.at2.walk hp w782 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ absurd j2 (isT (nv_not q) hl.2.1.1), fun st1 hl ↦ absurd hix (isT (nv_not q2) hl.2.1.1), fun st1 hl ↦ .done _ ?_, trivial⟩
  exact ⟨_, lp, _, .inr ⟨rfl, by omega, fun d hd ↦ j3 lp d hd⟩, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e782 fun _ hs ↦
    { toFLev := f.toFLev.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g65 := ix, g66 := f.g36 }⟩

omit hl in
theorem searchN (hy : y < 2 ^ 64) : ∀ (n b z : Nat) (g : Nat → BitVec 64) (st : MachineState), z ≤ n → At c737 (blks Os) (F737 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i y b z) g st →
    Ev (fun st' ↦ ∃ b' g', At c747 (blks Os) (F747 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i y b' 1) g' st') st
  | 0, b, z, g, st, hn, h => by have := h.p.hz; omega
  | n + 1, b, z, g, st, hn, h => (t737 hp hv ht hk hy h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨b', z', g1, hz, h1⟩ | h1
    · exact searchN hy n b' z' g1 st1 (by omega) h1
    · exact .done _ h1

omit ht hk hl in
theorem searchG (hy : y < 2 ^ 64) : ∀ (n b z : Nat) (g : Nat → BitVec 64) (st : MachineState), z ≤ n → At c761 (blks Os) (F761 v ob gp gc lp qb tp tc ts l ks.length Os i y b z) g st →
    Ev (fun st' ↦ ∃ b' g', At c782 (blks Os) (F782 v ob gp gc lp qb tp tc ts l ks.length Os i y b' 1) g' st') st
  | 0, b, z, g, st, hn, h => by have := h.p.hz; omega
  | n + 1, b, z, g, st, hn, h => (t761 hp hv hy h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨b', z', g1, hz, h1⟩ | h1
    · exact searchG hy n b' z' g1 st1 (by omega) h1
    · exact .done _ h1

/-- **The sibling of node `i`**: it is known, or its digest's place is found. -/
theorem sib (h : At c725 (blks Os) (FLev v ob gp gc lp qb tp tc ts l ks.length Os i) g st) :
    Ev (fun st' ↦ (gd ks i ^^^ 1 ∈ ks ∧ ∃ g', At c721 (blks Os) (FLev v ob gp gc lp qb tp tc ts l ks.length Os i) g' st') ∨
      (gd ks i ^^^ 1 ∉ ks ∧ ∃ m bp g', Src x v lp bp m (v.node l (gd ks i ^^^ 1)) ∧ At c793 (blks Os) (F793 v ob gp gc lp qb tp tc ts l ks.length Os i m bp) g' st')) st := by
  have hy : gd ks i ^^^ 1 < 2 ^ 64 := Nat.lt_trans (xor_lt (known_lt ht hk i h.p.hi) (by decide)) (by decide)
  have fin : ∀ {b g1 st1}, At c747 (blks Os) (F747 v ob gp gc lp qb tp tc ts l ks.length (gd ks) i (gd ks i ^^^ 1) b 1) g1 st1 → Ev (fun st' ↦ (gd ks i ^^^ 1 ∈ ks ∧ ∃ g', At c721 (blks Os) (FLev v ob gp gc lp qb tp tc ts l ks.length Os i) g' st') ∨
      (gd ks i ^^^ 1 ∉ ks ∧ ∃ m bp g', Src x v lp bp m (v.node l (gd ks i ^^^ 1)) ∧ At c793 (blks Os) (F793 v ob gp gc lp qb tp tc ts l ks.length Os i m bp) g' st')) st1 := fun {b g1 st1} h1 ↦
    (t747 hp hv ht hk hl h1).bind fun st2 h2 ↦ by
      rcases h2 with h2 | ⟨hn, h2 | ⟨g2, h2⟩ | ⟨g2, h2⟩⟩
      · exact .done _ (.inl h2)
      · exact .done _ (.inr ⟨hn, h2⟩)
      · exact (searchG hp hv hy _ _ _ g2 st2 (Nat.le_refl _) h2).bind fun st3 ⟨b', g3, h3⟩ ↦ (t782 hp hv ht hk hl h3).mono fun _ h ↦ .inr ⟨hn, h⟩
      · exact (t782 hp hv ht hk hl h2).mono fun _ h ↦ .inr ⟨hn, h⟩
  refine (t725 hp hv ht hk h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | ⟨g1, h1⟩
  · exact (searchN hp hv ht hk hy _ _ _ g1 st1 (Nat.le_refl _) h1).bind fun st2 ⟨b', g2, h2⟩ ↦ fin h2
  · exact fin h1

end

end

#guard_axioms sib

end ProverX64V3Clmul.Whir.LigeroOpen
