module

public import ProverX64V3Clmul.Whir.LigeroOpen.DedupFacts
import all ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels: of two siblings the second one is dropped

`dedup`: from `c811`, the known nodes, to `c898`, where the first `w` numbers of their block are the nodes without the siblings (`Ded`).
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open
open ProverX64V3Clmul.Whir.Open (Has)
open ProverAsm.Commit.X64.Rows (setAt)
open ProverAsm.Whir.Rec.OpenFirst (Ded xor_two put_ne put_self)

set_option Elab.async false
set_option linter.unusedSectionVars false

public section

local notation "Ev" => Eventually (step1 Host.exe)

/-- The siblings dropped, of the `K` nodes `F`. -/
abbrev De (K : Nat) (F G : Nat → Nat) (w a : Nat) : Prop := Ded (· >>> 1) K F G w a

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc l K k a w j : Nat} {ts : List (BitVec 64 × List UInt8)} {F G : Nat → Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (hp : Placed code k) (hv : Ok' x v)

local notation "Os" G => osLev v ob gp gc lp (v.kn qb K G) tp tc ts
local notation "At" => HAt x k
local notation "S898" => fun st' ↦ ∃ w G g', De K F G w K ∧ At c898 (blks (Os G)) (F898 v ob gp gc lp qb tp tc ts l K (Os G) w) g' st'

/-- The places of the last kept node. -/
theorem kp_eval {E : Env} {s : Sym} (h38 : E.vars 38 = qb) (hs : s.eval E = BitVec.ofNat 64 w) (h0 : 0 < w) : (kpS s).eval E = at8 qb (w - 1) := by
  have h1 : (pw (.var 38) s).eval E = qb + BitVec.ofNat 64 (8 * w) := gp8 (g := E.vars) h38 hs rfl
  exact (pv_neg h1 (c := 8) (by omega) (by decide)).trans (by rw [show 8 * w - 8 = 8 * (w - 1) by omega])

theorem FD.still {os : List Obj} {d d' : MachineData} {g' : Nat → BitVec 64} {env : Env} (h : FD v ob gp gc lp qb tp tc ts l K os g d) (hs : Same x (blks os) d.dmem d'.dmem (InLim env [])) (hg : ∀ j < 61, g' j = g j) (h68 : g' 68 = g 68) :
    FD v ob gp gc lp qb tp tc ts l K os g' d' :=
  { toLd := h.toLd.still hs fun j hj ↦ hg j (by omega), g54 := (hg 54 (by decide)).trans h.g54, g68 := h68.trans h.g68 }

theorem FD.keep' {os os' : List Obj} {d d' : MachineData} {g' : Nat → BitVec 64} (h : FD v ob gp gc lp qb tp tc ts l K os g d) (hb : Blk os' d'.dmem) (hg : ∀ j < 61, g' j = g j) (h68 : g' 68 = g 68) :
    FD v ob gp gc lp qb tp tc ts l K os' g' d' :=
  { toLd := h.toLd.keep' (fun j hj ↦ hg j (by omega)) hb, g54 := (hg 54 (by decide)).trans h.g54, g68 := h68.trans h.g68 }

include hp hv

omit hp hv in
/-- A test whether two nodes are siblings. -/
theorem sib_q {E : Env} {s t : Sym} {m n : Nat} (hs : s.eval E = BitVec.ofNat 64 m) (ht : t.eval E = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .xor .W64 s t) (.lit 2)).eval E = decide (m >>> 1 = n >>> 1) :=
  (nv_lt (nv_xor hs ht) (nv_lit 2) (Nat.xor_lt_two_pow hm hn) (by decide)).trans (decide_eq_decide.mpr (xor_two m n))

/-- **One node is its own list**; of more the first two are read. -/
theorem t811 (h0 : 0 < K) (h : At c811 (blks (Os F)) (FD v ob gp gc lp qb tp tc ts l K (Os F)) g st) :
    Ev (fun st' ↦ (S898) st' ∨ (2 ≤ K ∧ ∃ g', At c817 (blks (Os F)) (FD v ob gp gc lp qb tp tc ts l K (Os F)) g' st')) st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have q := nv_eq (E := c811.envAt k g st.data) (gv f.g54) (nv_lit 1) (by omega) (by decide)
  refine h.at2.walk hp w811 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have e := isT q hl.2.1.1
    refine ⟨1, F, _, Eq.mp (congrArg (De K F F 1) e.symm) (Ded.one h0), h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e811e fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := rfl, h0 := by decide, hw := h0, g62 := HeapWalk.gp f.g38 (nv_lit 8) }
  · have e := isF q hl.2.1.1
    have h2 : 2 ≤ K := by omega
    exact ⟨h2, _, h.to hv.ok (F817.good hv h2) hv.F hl e811 fun _ hs ↦ f.still hs (fun _ _ ↦ rfl) rfl⟩

local notation "S832" => fun st' ↦ ∃ j g', De K F F (j + 2) (j + 2) ∧ At c832 (blks (Os F)) (F832 v ob gp gc lp qb tp tc ts l K (Os F) j) g' st'
local notation "S845" => fun st' ↦ ∃ a w g', De K F F w a ∧ At c845 (blks (Os F)) (F845 v ob gp gc lp qb tp tc ts l K (Os F) a w) g' st'

/-- **The first two nodes.** -/
theorem t817 (h2 : 2 ≤ K) (h : At c817 (blks (Os F)) (FD v ob gp gc lp qb tp tc ts l K (Os F)) g st) : Ev (fun st' ↦ (S832) st' ∨ (S845) st' ∨ (S898) st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have l0 : (Sym.load 4 0 8).eval (c817.envAt k g st.data) = BitVec.ofNat 64 (F 0) := readO (o := 0) (i := 0) (r := 4) (sz := 16) rfl (f.g38.trans (at8_zero _)) z4 (by omega)
  have l1 : (Sym.load 4 8 8).eval (c817.envAt k g st.data) = BitVec.ofNat 64 (F 1) := readO (o := 1) (i := 0) (r := 4) (sz := 16) rfl (f.g38.trans (at8_zero _)) z4 (by omega)
  have q := sib_q l0 l1 (z4.lt (by omega)) (z4.lt (by omega))
  have q2 := nv_eq (E := c817.envAt k g st.data) (gv f.g54) (nv_lit 2) (by omega) (by decide)
  have d1 := Ded.one (key := (· >>> 1)) (F := F) (show 0 < K by omega)
  refine h.at2.walk hp w817 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr (.inl ?_)), fun st1 hl ↦ .done _ (.inr (.inr ?_)), trivial⟩
  · have e := isT (nv_not q) hl.2.1.1
    refine ⟨0, _, d1.scan h2 e, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e817n fun _ hs ↦ ?_⟩
    exact { toFD := f.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := rfl, g63 := nv_neg (gv f.g54) (c := 2) h2 (by decide) (by decide), hj := h2 }
  · have e := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have e2 := isT (nv_not q2) hl.2.1.1
    refine ⟨2, 1, _, d1.skip h2 e, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e817y fun _ hs ↦ ?_⟩
    exact { toFD := f.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := rfl, g62 := rfl, h0 := by decide, hw := by decide, lt := by decide, ha := by omega }
  · have e := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have e2 := Decidable.not_not.mp (isF (nv_not q2) hl.2.1.1)
    refine ⟨1, F, _, Eq.mp (congrArg (De K F F 1) e2.symm) (d1.skip h2 e), h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e817e fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := rfl, h0 := by decide, hw := by omega, g62 := HeapWalk.gp f.g38 (nv_lit 8) }

/-- **The search for two siblings**: none is left, or two more nodes are read. -/
theorem t832 (hd : De K F F (j + 2) (j + 2)) (h : At c832 (blks (Os F)) (F832 v ob gp gc lp qb tp tc ts l K (Os F) j) g st) :
    Ev (fun st' ↦ (S898) st' ∨ ∃ g', At c834 (blks (Os F)) (F834 v ob gp gc lp qb tp tc ts l K (Os F) j) g' st') st := by
  have f := h.p
  have hj := f.hj
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have q := nv_eq (E := c832.envAt k g st.data) (gv f.g63) (gv f.g61) (by omega) (by omega)
  refine h.at2.walk hp w832 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have e := isT q hl.2.1.1
    refine ⟨K, F, _, by rwa [show j + 2 = K by omega] at hd, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e832e fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := f.g54, h0 := by omega, hw := Nat.le_refl _, g62 := HeapWalk.gp f.g38 (gv f.g68) }
  · have e := isF q hl.2.1.1
    refine ⟨_, h.to hv.ok (F834.good hv) hv.F hl e832 fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := f.g61, g63 := f.g63, hj := hj, lt := by omega
            g70 := (pv_add (gp8 f.g38 (gv f.g61)) (nv_lit 8)).trans (by rw [show 8 * j + 8 = 8 * (j + 1) by omega]) }

/-- **Two nodes are compared.** -/
theorem t834 (hd : De K F F (j + 2) (j + 2)) (h : At c834 (blks (Os F)) (F834 v ob gp gc lp qb tp tc ts l K (Os F) j) g st) :
    Ev (fun st' ↦ (∃ g', De K F F (j + 1 + 2) (j + 1 + 2) ∧ At c832 (blks (Os F)) (F832 v ob gp gc lp qb tp tc ts l K (Os F) (j + 1)) g' st') ∨ (S845) st' ∨ (S898) st') st := by
  have f := h.p
  have hlt := f.lt
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have l0 : (Sym.load 4 0 8).eval (c834.envAt k g st.data) = BitVec.ofNat 64 (F (j + 1)) := readO (o := 0) (i := j + 1) (r := 4) (sz := 16) rfl f.g70 z4 (by omega)
  have l1 : (Sym.load 4 8 8).eval (c834.envAt k g st.data) = BitVec.ofNat 64 (F (j + 2)) := readO (o := 1) (i := j + 1) (r := 4) (sz := 16) rfl f.g70 z4 (by omega)
  have q := sib_q l0 l1 (z4.lt (by omega)) (z4.lt (by omega))
  have e3 : (Sym.bin .add .W64 (.var 61) (.lit 3)).eval (c834.envAt k g st.data) = BitVec.ofNat 64 (j + 3) := nv_add (gv f.g61) (nv_lit 3)
  have e2 : (Sym.bin .add .W64 (.lit 2) (.var 61)).eval (c834.envAt k g st.data) = BitVec.ofNat 64 (j + 2) := (nv_add (nv_lit 2) (gv f.g61)).trans (by rw [Nat.add_comm])
  have q3 := nv_lt e3 (gv f.g54) (by omega) (by omega)
  refine h.at2.walk hp w834 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr (.inr ?_)), fun st1 hl ↦ .done _ (.inr (.inl ?_)), trivial⟩
  · have e := isT (nv_not q) hl.2.1.1
    refine ⟨_, hd.scan hlt e, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e834n fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := nv_add (gv f.g61) (nv_lit 1), g63 := f.g63, hj := by omega }
  · have e := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have e4 := isT (nv_not q3) hl.2.1.1
    have hd' := hd.skip hlt e
    rw [show j + 2 + 1 = K by omega] at hd'
    refine ⟨j + 2, F, _, hd', h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e834e fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := e2, h0 := by omega, hw := by omega, g62 := gp8 f.g38 e2 }
  · have e := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have e4 := Decidable.not_not.mp (isF (nv_not q3) hl.2.1.1)
    refine ⟨j + 3, j + 2, _, hd.skip hlt e, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e834y fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := e3, g62 := e2, h0 := by omega, hw := by omega, lt := by omega, ha := e4 }

/-- **The search's loop.** -/
theorem scan : ∀ (n j : Nat) (g : Nat → BitVec 64) (st : MachineState), K - j ≤ n → De K F F (j + 2) (j + 2) → At c832 (blks (Os F)) (F832 v ob gp gc lp qb tp tc ts l K (Os F) j) g st → Ev (fun st' ↦ (S845) st' ∨ (S898) st') st
  | 0, j, g, st, hn, hd, h => by have := h.p.hj; omega
  | n + 1, j, g, st, hn, hd, h => (t832 hp hv hd h).bind fun st1 h1 ↦ by
    rcases h1 with h1 | ⟨g1, h1⟩
    · exact .done _ (.inr h1)
    · have hj := h.p.hj
      refine (t834 hp hv hd h1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨g2, hd2, h2⟩ | h2
      · exact scan n (j + 1) g2 st2 (by omega) hd2 h2
      · exact .done _ h2

/-- **The parity of the nodes that are left.** -/
theorem t845 (h : At c845 (blks (Os G)) (F845 v ob gp gc lp qb tp tc ts l K (Os G) a w) g st) :
    Ev (fun st' ↦ (∃ g', At c860 (blks (Os G)) (F860 v ob gp gc lp qb tp tc ts l K (Os G) a w) g' st') ∨ ∃ g', At c850 (blks (Os G)) (F850 v ob gp gc lp qb tp tc ts l K (Os G) a w) g' st') st := by
  have f := h.p
  have hlt := f.lt
  have ha := f.ha
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have q := nv_odd (nv_sub32 (nv_trunc (gv (E := c845.envAt k g st.data) f.g54)) (gv f.g61))
  have e63 : (Sym.bin .add .W64 (.var 61) (.lit 1)).eval (c845.envAt k g st.data) = BitVec.ofNat 64 (a + 1) := nv_add (gv f.g61) (nv_lit 1)
  refine h.at2.walk hp w845 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have e := isT q hl.2.1.1
    refine ⟨_, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e845 fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := f.g61, g62 := f.g62, h0 := f.h0, hw := f.hw, lt := hlt, ha := by omega, even := by omega, g63 := .inr ⟨e63, ha⟩ }
  · have e := isF q hl.2.1.1
    refine ⟨_, h.to hv.ok (F850.good hv) hv.F hl e845o fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := f.g61, g62 := f.g62, h0 := f.h0, hw := f.hw, lt := hlt, ha := ha, odd := by omega, g63 := e63
            g70 := kp_eval f.g38 (gv f.g62) f.h0, g71 := gp8 f.g38 (gv f.g61) }

omit hp in
/-- **A node goes to the end of the kept ones.** -/
theorem pushed {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {st1 : MachineState} {y : Nat} (h : At A (blks (Os G)) P g st) (hb : Blk (Os G) st.data.dmem) (hm : Match (A.envAt k g st.data) S st1.data)
    (hs : Same x (blks (Os G)) st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) [(5, 8, 16)])) (hr : (A.regions g)[5]? = some (g 70, 16)) (g70 : g 70 = at8 qb (w - 1)) (h0 : 0 < w) (hw : w < K)
    (hS : S ∈ [w850.S1, w873.S1, w881.S1]) (hF : (Sym.load 4 0 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 y) (hy : y < 2 ^ 64) : Blk (Os (setAt G w y)) st1.data.dmem :=
  wrote (w := w) (c := 1) (r := 5) (lo := 1) (sz := 2) (i := 70) (u := w - 1) (F := fun _ ↦ .load 4 0 8) hv h hb hm hs hr g70 (by omega) (by decide) (by omega) (by decide)
    (fun j hj t ht ↦ by obtain rfl : j = 0 := by omega
                        exact mPush S hS t ht)
    (fun j hj ↦ by obtain rfl : j = 0 := by omega
                   rw [Nat.add_zero, put_self]; exact ⟨hF, hy⟩) fun j _ hj ↦ put_ne _ _ (by omega)

local notation "S860" => fun st' ↦ ∃ a w G g', De K F G w a ∧ At c860 (blks (Os G)) (F860 v ob gp gc lp qb tp tc ts l K (Os G) a w) g' st'

/-- **One node of an odd number.** -/
theorem t850 (hd : De K F G w a) (h : At c850 (blks (Os G)) (F850 v ob gp gc lp qb tp tc ts l K (Os G) a w) g st) : Ev (S860) st := by
  have f := h.p
  have hlt := f.lt
  have ha := f.ha
  have h0 := f.h0
  have hod := f.odd
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have l5 : (Sym.load 5 0 8).eval (c850.envAt k g st.data) = BitVec.ofNat 64 (G (w - 1)) := readN (r := 5) (sz := 16) rfl f.g70 z4 (by omega)
  have l4 : (Sym.load 4 0 8).eval (c850.envAt k g st.data) = BitVec.ofNat 64 (F a) := (readN (r := 4) (sz := 8) rfl f.g71 z4 ha).trans (by rw [hd.rest a (Nat.le_refl _)])
  have hFa : F a < 2 ^ 64 := by rw [← hd.rest a (Nat.le_refl _)]; exact z4.lt ha
  have q := sib_q l5 l4 (z4.lt (by omega)) hFa
  refine h.at2.walk hp w850 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ?_, fun st1 hl ↦ .done _ ?_, trivial⟩
  · refine ⟨a + 1, w, G, _, hd.skip ha (isT q hl.2.1.1), h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e850 fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := f.g63, g62 := f.g62, h0 := h0, hw := by omega, lt := by omega, ha := ha, even := by omega, g63 := .inl f.g63 }
  · refine ⟨a + 1, w + 1, _, _, hd.push ha (isF q hl.2.1.1), HAt.toK h hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e850p fun hs ↦ ?_⟩
    exact { toFD := f.toFD.keep' (pushed hv h f.blk hl.1 hs rfl f.g70 h0 (by omega) (by simp) l4 hFa) (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl
            g61 := f.g63, g62 := nv_add (gv f.g62) (nv_lit 1), h0 := by omega, hw := by omega, lt := by omega, ha := ha, even := by omega, g63 := .inl f.g63 }

local notation "S873" => fun st' ↦ ∃ a w G g', (K - a) % 2 = 0 ∧ De K F G w a ∧ At c873 (blks (Os G)) (F873 v ob gp gc lp qb tp tc ts l K (Os G) a w) g' st'

/-- **No node is left, or two more.** -/
theorem t860 (hd : De K F G w a) (h : At c860 (blks (Os G)) (F860 v ob gp gc lp qb tp tc ts l K (Os G) a w) g st) : Ev (fun st' ↦ (S873) st' ∨ (S898) st') st := by
  have f := h.p
  have hlt := f.lt
  have ha := f.ha
  have h0 := f.h0
  have hev := f.even
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have q : (SBool.cmp .eq .W64 (.var 54) (.var 63)).eval (c860.envAt k g st.data) = decide (K = a) := by
    rcases f.g63 with e | ⟨e, h1⟩
    · exact nv_eq (gv f.g54) (gv e) (by omega) (by omega)
    · exact (nv_eq (gv f.g54) (gv e) (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega))
  have q0 := nv_z (E := c860.envAt k g st.data) (gv f.g62) (by omega)
  refine h.at2.walk hp w860 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ absurd (isT q0 hl.2.1.1) (by omega), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have e := isT (nv_not q) hl.2.1.1
    refine ⟨a, w, G, _, hev, hd, h.to hv.ok (F873.good hv) hv.F hl e860 fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := f.g61, g62 := f.g62, h0 := h0, hw := f.hw, lt := hlt, ha := by omega
            g70 := kp_eval f.g38 (gv f.g62) h0, g71 := gp8 f.g38 (gv f.g61) }
  · have e := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    refine ⟨w, G, _, by rwa [← e] at hd, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e860e fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := f.g62, h0 := h0, hw := by omega, g62 := gp8 f.g38 (gv f.g62) }

/-- **The first of two nodes.** -/
theorem t873 (hev : (K - a) % 2 = 0) (hd : De K F G w a) (h : At c873 (blks (Os G)) (F873 v ob gp gc lp qb tp tc ts l K (Os G) a w) g st) :
    Ev (fun st' ↦ ∃ w G g', De K F G w (a + 1) ∧ At c881 (blks (Os G)) (F881 v ob gp gc lp qb tp tc ts l K (Os G) a w) g' st') st := by
  have f := h.p
  have hlt := f.lt
  have ha := f.ha
  have h0 := f.h0
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have l5 : (Sym.load 5 0 8).eval (c873.envAt k g st.data) = BitVec.ofNat 64 (G (w - 1)) := readN (r := 5) (sz := 16) rfl f.g70 z4 (by omega)
  have l4 : (Sym.load 4 0 8).eval (c873.envAt k g st.data) = BitVec.ofNat 64 (F a) := (readN (r := 4) (sz := 8) rfl f.g71 z4 ha).trans (by rw [hd.rest a (Nat.le_refl _)])
  have hFa : F a < 2 ^ 64 := by rw [← hd.rest a (Nat.le_refl _)]; exact z4.lt ha
  have q := sib_q l5 l4 (z4.lt (by omega)) hFa
  have e71 : (Sym.bin .add .W64 (.lit 8) (.var 71)).eval (c873.envAt k g st.data) = at8 qb (a + 1) := (gq' f.g71).trans (by rw [show 8 + 8 * a = 8 * (a + 1) by omega])
  refine h.at2.walk hp w873 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ?_, fun st1 hl ↦ .done _ ?_, trivial⟩
  · refine ⟨w, G, _, hd.skip ha (isT q hl.2.1.1), h.to hv.ok (F881.good hv) hv.F hl e873 fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := f.g61, g62 := f.g62, h0 := h0, hw := by omega, ha := by omega, g70 := f.g70, g71 := e71 }
  · refine ⟨w + 1, _, _, hd.push ha (isF q hl.2.1.1), HAt.toK h hv.ok (F881.good hv) hv.F hl e873p fun hs ↦ ?_⟩
    exact { toFD := f.toFD.keep' (pushed hv h f.blk hl.1 hs rfl f.g70 h0 (by omega) (by simp) l4 hFa) (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl
            g61 := f.g61, g62 := nv_add (gv f.g62) (nv_lit 1), h0 := by omega, hw := by omega, ha := by omega, g70 := (gq' f.g70).trans (by rw [show 8 + 8 * (w - 1) = 8 * (w + 1 - 1) by omega]), g71 := e71 }

/-- **The second of two nodes.** -/
theorem t881 (hd : De K F G w (a + 1)) (h : At c881 (blks (Os G)) (F881 v ob gp gc lp qb tp tc ts l K (Os G) a w) g st) :
    Ev (fun st' ↦ ∃ w G g', De K F G w (a + 2) ∧ At c869 (blks (Os G)) (F869 v ob gp gc lp qb tp tc ts l K (Os G) a w) g' st') st := by
  have f := h.p
  have hlt := f.hw
  have ha := f.ha
  have h0 := f.h0
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have l5 : (Sym.load 5 0 8).eval (c881.envAt k g st.data) = BitVec.ofNat 64 (G (w - 1)) := readN (r := 5) (sz := 16) rfl f.g70 z4 (by omega)
  have l4 : (Sym.load 4 0 8).eval (c881.envAt k g st.data) = BitVec.ofNat 64 (F (a + 1)) := (readN (r := 4) (sz := 8) rfl f.g71 z4 ha).trans (by rw [hd.rest _ (Nat.le_refl _)])
  have hFa : F (a + 1) < 2 ^ 64 := by rw [← hd.rest _ (Nat.le_refl _)]; exact z4.lt ha
  have q := sib_q l5 l4 (z4.lt (by omega)) hFa
  refine h.at2.walk hp w881 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ?_, fun st1 hl ↦ .done _ ?_, trivial⟩
  · refine ⟨w, G, _, hd.skip ha (isT q hl.2.1.1), h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e881 fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun _ _ ↦ rfl) rfl, g61 := f.g61, g62 := f.g62, h0 := h0, hw := by omega, ha := by omega }
  · refine ⟨w + 1, _, _, hd.push ha (isF q hl.2.1.1), HAt.toK h hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e881p fun hs ↦ ?_⟩
    exact { toFD := f.toFD.keep' (pushed hv h f.blk hl.1 hs rfl f.g70 h0 (by omega) (by simp) l4 hFa) (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl
            g61 := f.g61, g62 := nv_add (gv f.g62) (nv_lit 1), h0 := by omega, hw := by omega, ha := by omega }

/-- **Two nodes are done.** -/
theorem t869 (hd : De K F G w (a + 2)) (h : At c869 (blks (Os G)) (F869 v ob gp gc lp qb tp tc ts l K (Os G) a w) g st) :
    Ev (fun st' ↦ (∃ g', At c873 (blks (Os G)) (F873 v ob gp gc lp qb tp tc ts l K (Os G) (a + 2) w) g' st') ∨ (S898) st') st := by
  have f := h.p
  have hlt := f.hw
  have ha := f.ha
  have h0 := f.h0
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have e2 : (Sym.bin .add .W64 (.lit 2) (.var 61)).eval (c869.envAt k g st.data) = BitVec.ofNat 64 (a + 2) := (nv_add (nv_lit 2) (gv f.g61)).trans (by rw [Nat.add_comm])
  have q := nv_eq (E := c869.envAt k g st.data) (gv f.g54) e2 (by omega) (by omega)
  have q0 := nv_z (E := c869.envAt k g st.data) (gv f.g62) (by omega)
  refine h.at2.walk hp w869 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ absurd (isT q0 hl.2.1.1) (by omega), fun st1 hl ↦ .done _ (.inr ?_), fun st1 hl ↦ .done _ (.inl ?_), trivial⟩
  · have e := isT q hl.2.1.2.1
    refine ⟨w, G, _, by rwa [← e] at hd, h.to hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e869e fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := f.g62, h0 := h0, hw := by omega, g62 := gp8 f.g38 (gv f.g62) }
  · have e := isF q hl.2.1.1
    refine ⟨_, h.to hv.ok (F873.good hv) hv.F hl e869 fun _ hs ↦ ?_⟩
    exact { toFD := f.toFD.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 61) (by decide) _ hj) rfl, g61 := e2, g62 := f.g62, h0 := h0, hw := by omega, lt := hlt, ha := by omega
            g70 := kp_eval f.g38 (gv f.g62) h0, g71 := gp8 f.g38 e2 }

/-- **The loop that drops the siblings.** -/
theorem drop : ∀ (n a w : Nat) (G : Nat → Nat) (g : Nat → BitVec 64) (st : MachineState), K - a ≤ n → (K - a) % 2 = 0 → De K F G w a → At c873 (blks (Os G)) (F873 v ob gp gc lp qb tp tc ts l K (Os G) a w) g st → Ev (S898) st
  | 0, a, w, G, g, st, hn, _, hd, h => by have := h.p.ha; omega
  | n + 1, a, w, G, g, st, hn, hev, hd, h => (t873 hp hv hev hd h).bind fun st1 ⟨w1, G1, g1, hd1, h1⟩ ↦ (t881 hp hv hd1 h1).bind fun st2 ⟨w2, G2, g2, hd2, h2⟩ ↦ by
    have := h.p.ha
    refine (t869 hp hv hd2 h2).bind fun st3 h3 ↦ ?_
    rcases h3 with ⟨g3, h3⟩ | h3
    · exact drop n (a + 2) w2 G2 g3 st3 (by omega) (by omega) hd2 h3
    · exact .done _ h3

/-- **The siblings are dropped.** -/
theorem dedup (h0 : 0 < K) (h : At c811 (blks (Os F)) (FD v ob gp gc lp qb tp tc ts l K (Os F)) g st) : Ev (S898) st := by
  have fin : ∀ {st1}, (S860) st1 → Ev (S898) st1 := fun {st1} ⟨a, w, G, g1, hd, h1⟩ ↦ (t860 hp hv hd h1).bind fun st2 h2 ↦ by
    rcases h2 with ⟨a, w, G, g2, hev, hd, h2⟩ | h2
    · exact drop hp hv _ a w G g2 st2 (Nat.le_refl _) hev hd h2
    · exact .done _ h2
  have mid : ∀ {st1}, (S845) st1 → Ev (S898) st1 := fun {st1} ⟨a, w, g1, hd, h1⟩ ↦ (t845 hp hv h1).bind fun st2 h2 ↦ by
    rcases h2 with ⟨g2, h2⟩ | ⟨g2, h2⟩
    · exact fin ⟨a, w, F, g2, hd, h2⟩
    · exact (t850 hp hv hd h2).bind fun _ h ↦ fin h
  refine (t811 hp hv h0 h).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨h2, g1, h1⟩
  · exact .done _ h1
  · refine (t817 hp hv h2 h1).bind fun st2 h2 ↦ ?_
    rcases h2 with ⟨j, g2, hd, h2⟩ | h2 | h2
    · refine (scan hp hv _ j g2 st2 (Nat.le_refl _) hd h2).bind fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3
      · exact mid h3
      · exact .done _ h3
    · exact mid h2
    · exact .done _ h2

end

end

#guard_axioms dedup

end ProverX64V3Clmul.Whir.LigeroOpen
