module

public import ProverX64V3Clmul.Whir.LigeroOpen.DedupFacts
import all ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels: the nodes are halved

`halve`: from `c898`, `w` nodes, to `c676`, where each of them is its parent: 16 a turn (`t918`), then 4 a turn (`t944`), then one by one (`t954`).
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open

set_option Elab.async false
set_option linter.unusedSectionVars false

public section

local notation "Ev" => Eventually (step1 Host.exe)

theorem and12 (w : Nat) : w &&& 12 = 0 ↔ w % 16 < 4 := by
  have h : w &&& 12 = w % 16 &&& 12 := calc
    w &&& 12 = w &&& (15 &&& 12) := rfl
    _ = (w &&& 15) &&& 12 := (Nat.and_assoc ..).symm
    _ = w % 16 &&& 12 := by rw [show w &&& 15 = w % 16 from Nat.and_two_pow_sub_one_eq_mod w 4]
  rw [h]
  exact (by decide : ∀ r < 16, (r &&& 12 = 0 ↔ r < 4)) _ (Nat.mod_lt _ (by decide))

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc l K k w i : Nat} {ts : List (BitVec 64 × List UInt8)} {G : Nat → Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (hp : Placed code k) (hv : Ok' x v)

local notation "Os" G => osLev v ob gp gc lp (v.kn qb K G) tp tc ts
local notation "At" => HAt x k
local notation "H" i => hvd G i
local notation "S676" => fun st' ↦ ∃ g', At c676 (blks (Os (H w))) (F676 v ob gp gc lp qb tp tc ts l K (Os (H w)) w) g' st'
local notation "S954" => fun st' ↦ ∃ i g', At c954 (blks (Os (H i))) (F954 v ob gp gc lp qb tp tc ts l K (Os (H i)) w i) g' st'
local notation "S944" => fun st' ↦ ∃ i g', At c944 (blks (Os (H i))) (F918 v ob gp gc lp qb tp tc ts l K (Os (H i)) 4 w i) g' st'

theorem mk_ev {E : Env} {s : Sym} (hs : s.eval E = BitVec.ofNat 64 w) (hw : w < 2 ^ 38) : (mk16 s).eval E = BitVec.ofNat 64 (16 * (w / 16)) ∧ (mk4 s).eval E = BitVec.ofNat 64 (4 * (w / 4)) := by
  refine ⟨(nv_and2 hs (nv_lit _)).trans (num_eq ?_), (nv_and2 (nv_lit _) hs).trans (num_eq ?_)⟩
  · exact mask_eq (n := w) (k := 4) (j := 58) (by omega)
  · rw [Nat.and_comm]
    exact mask_eq (n := w) (k := 2) (j := 60) (by omega)

theorem hvd0 (G : Nat → Nat) : hvd G 0 = G := funext fun j ↦ ite_eq_right (Nat.not_lt_zero j)

/-- **A turn's write**: `c` more nodes are halved. -/
theorem halved {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {S : SState} {st1 : MachineState} {c r : Nat} (hv : Ok' x v) (h : At A (blks (Os (H i))) P g st) (hb : Blk (Os (H i)) st.data.dmem) (hm : Match (A.envAt k g st.data) S st1.data)
    (hs : Same x (blks (Os (H i))) st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) [(4, 8 * 0, 8 * (0 + c))])) (hr : (A.regions g)[4]? = some (g r, 8 * c)) (hg : g r = at8 qb i) (h0 : 0 < c) (hi : i + c ≤ K)
    (hf : ∀ j < c, ∀ t < 8, findWrite 4 (8 * j + t) S.mem = some (half (.load 4 (8 * j) 8), t)) : Blk (Os (H (i + c))) st1.data.dmem := by
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp hb kn_mem
  refine wrote (w := i) (c := c) (r := 4) (lo := 0) (sz := c) (i := r) (u := i) (F := fun j ↦ half (.load 4 (8 * j) 8)) hv h hb hm hs hr hg rfl (by omega) hi h0 (fun j hj t ht ↦ by rw [Nat.zero_add]; exact hf j hj t ht)
    (fun j hj ↦ ?_) fun j _ hj ↦ ?_
  · have h1 : (Sym.load 4 (8 * j) 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 ((H i) (i + j)) := readO (r := 4) (sz := 8 * c) hr hg z4 (by omega)
    have h2 := z4.lt (i := i + j) (by omega)
    have e1 : (H i) (i + j) = G (i + j) := ite_eq_right (by omega)
    have e2 : (H (i + c)) (i + j) = G (i + j) >>> 1 := ite_eq_left (by omega)
    rw [e1] at h1 h2
    rw [e2]
    exact ⟨nv_shrv h1 (nv_lit 1) h2 (by decide), by rw [Nat.shiftRight_eq_div_pow]; omega⟩
  · unfold hvd
    by_cases h1 : j < i
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]

include hp hv

/-- **How many nodes there are.** -/
theorem t898 (h : At c898 (blks (Os G)) (F898 v ob gp gc lp qb tp tc ts l K (Os G) w) g st) :
    Ev (fun st' ↦ (S954) st' ∨ (S944) st' ∨ ∃ g', At c918 (blks (Os (H 0))) (F918 v ob gp gc lp qb tp tc ts l K (Os (H 0)) 16 w 0) g' st') st := by
  have f := h.p
  have h0 := f.h0
  have hw := f.hw
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have e1 : (Sym.bin .add .W64 (.var 62) (.var 49)).eval (c898.envAt k g st.data) = BitVec.ofNat 64 (8 * (w - 1)) := by
    refine (ChunkWalk.add64 _ _).trans ?_
    show g 62 + g 49 = _
    rw [f.g62, f.g49]
    show qb + BitVec.ofNat 64 (8 * w) + _ = _
    rw [show 8 * w = 8 * (w - 1) + 8 by omega, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (8 * (w - 1)) = y
    bv_omega
  have e2 : shS.eval (c898.envAt k g st.data) = BitVec.ofNat 64 w := (nv_add (nv_shr e1 (by omega) (n := 3) (by decide)) (nv_lit 1)).trans (num_eq (by omega))
  obtain ⟨e3, e4⟩ := mk_ev e2 (by omega)
  have q1 := nv_lt e1 (nv_lit 24) (by omega) (by decide)
  have q2 := nv_lt e1 (nv_lit 120) (by omega) (by decide)
  have hG := hvd0 G
  refine h.at2.walk hp w898 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr (.inr ?_)), fun st1 hl ↦ .done _ (.inr (.inl ?_)), trivial⟩
  · rw [← hG] at h f
    refine ⟨0, _, h.to hv.ok (F954.good hv) hv.F hl e898o fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g65 := f.g38.trans (at8_zero _), hi := h0 }
  · have c1 := isT (nv_not q2) hl.2.1.1
    rw [← hG] at h f
    refine ⟨_, h.to hv.ok (F918.good hv) hv.F hl e898x fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g63 := e2, g64 := e3, g65 := gp8 f.g38 e3, g66 := rfl, g70 := f.g38.trans (at8_zero _), hi := by omega, hc := rfl }
  · have c1 := isF q1 hl.2.1.2.1
    rw [← hG] at h f
    refine ⟨0, _, h.to hv.ok (F944.good hv) hv.F hl e898f fun _ hs ↦ ?_⟩
    exact { toLd := f.toLd.still hs fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj, g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g63 := e2, g64 := e4, g65 := gp8 f.g38 e4, g66 := rfl, g70 := f.g38.trans (at8_zero _), hi := by omega, hc := rfl }

/-- **Sixteen nodes.** -/
theorem t918 (h : At c918 (blks (Os (H i))) (F918 v ob gp gc lp qb tp tc ts l K (Os (H i)) 16 w i) g st) :
    Ev (fun st' ↦ (∃ g', At c918 (blks (Os (H (i + 16)))) (F918 v ob gp gc lp qb tp tc ts l K (Os (H (i + 16))) 16 w (i + 16)) g' st') ∨ (S676) st' ∨ (S954) st' ∨ (S944) st') st := by
  have f := h.p
  have h0 := f.h0
  have hw := f.hw
  have hi := f.hi
  have hc := f.hc
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have ei : (Sym.bin .add .W64 (.lit 16) (.var 66)).eval (c918.envAt k g st.data) = BitVec.ofNat 64 (i + 16) := (nv_add (nv_lit 16) (gv f.g66)).trans (by rw [Nat.add_comm])
  have q := nv_eq (E := c918.envAt k g st.data) (gv f.g64) ei (by omega) (by omega)
  have q1 := nv_eq (E := c918.envAt k g st.data) (gv f.g63) (gv f.g64) (by omega) (by omega)
  have h12 : w &&& 12 ≤ 12 := Nat.and_le_right
  have q2 := nv_eq8 (nv_and (w := .W8) (m := 12) (gv (E := c918.envAt k g st.data) f.g63) (by decide) (by decide)) (nv_lit 0) (by omega) (by decide)
  have e4 := (mk_ev (gv (E := c918.envAt k g st.data) f.g63) (by omega)).2
  have bk : ∀ {S : SState} {st1 : MachineState}, S ∈ [w918.S0, w918.S1, w918.S2, w918.S3] → Match (c918.envAt k g st.data) S st1.data → Same x (blks (Os (H i))) st.data.dmem st1.data.dmem (InLim (c918.envAt k g st.data) [(4, 0, 128)]) →
      Blk (Os (H (i + 16))) st1.data.dmem := fun hS hm hs ↦ halved (c := 16) (r := 70) hv h f.blk hm hs rfl f.g70 (by decide) (by omega) (m918 _ hS)
  refine h.at2.walk hp w918 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr (.inl ?_)), fun st1 hl ↦ .done _ (.inr (.inr (.inl ?_))), fun st1 hl ↦ .done _ (.inr (.inr (.inr ?_))), trivial⟩
  · have c1 := isT (nv_not q) hl.2.1.1
    refine ⟨_, HAt.toK h hv.ok (F918.good hv) hv.F hl e918 fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj) (bk (by simp) hl.1 hs), g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g63 := f.g63, g64 := f.g64, g65 := f.g65, g66 := ei, g70 := gp8 f.g38 ei, hi := by omega, hc := by omega }
  · have c1 := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have c2 := isT q1 hl.2.1.1
    have e : i + 16 = w := by omega
    have bk' := fun hS hm hs ↦ e ▸ bk (S := w918.S1) (st1 := st1) hS hm hs
    refine ⟨_, HAt.toK h hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e918e fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ rfl) (bk' (by simp) hl.1 hs), g61 := f.g61, h0 := h0, hw := hw }
  · have c1 := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.2.1)
    have c2 := isF q1 hl.2.1.2.1
    have c3 := (and12 w).mp (isT q2 hl.2.1.1)
    refine ⟨i + 16, _, HAt.toK h hv.ok (F954.good hv) hv.F hl e918o fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ rfl) (bk (by simp) hl.1 hs), g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g65 := f.g65.trans (by rw [c1]), hi := by omega }
  · have c1 := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.2.1)
    have c2 := isF q1 hl.2.1.2.1
    have c3 := mt (and12 w).mpr (isF q2 hl.2.1.1)
    have g66' : g 64 = BitVec.ofNat 64 (i + 16) := f.g64.trans (by rw [c1])
    refine ⟨i + 16, _, HAt.toK h hv.ok (F944.good hv) hv.F hl e918f fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj) (bk (by simp) hl.1 hs), g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g63 := f.g63, g64 := e4, g65 := gp8 f.g38 e4, g66 := g66', g70 := gp8 f.g38 (gv g66'), hi := by omega, hc := by omega }

/-- **Four nodes.** -/
theorem t944 (h : At c944 (blks (Os (H i))) (F918 v ob gp gc lp qb tp tc ts l K (Os (H i)) 4 w i) g st) :
    Ev (fun st' ↦ (∃ g', At c944 (blks (Os (H (i + 4)))) (F918 v ob gp gc lp qb tp tc ts l K (Os (H (i + 4))) 4 w (i + 4)) g' st') ∨ (S676) st' ∨ (S954) st') st := by
  have f := h.p
  have h0 := f.h0
  have hw := f.hw
  have hi := f.hi
  have hc := f.hc
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have ei : (Sym.bin .add .W64 (.lit 4) (.var 66)).eval (c944.envAt k g st.data) = BitVec.ofNat 64 (i + 4) := (nv_add (nv_lit 4) (gv f.g66)).trans (by rw [Nat.add_comm])
  have q := nv_eq (E := c944.envAt k g st.data) (gv f.g64) ei (by omega) (by omega)
  have q1 := nv_eq (E := c944.envAt k g st.data) (gv f.g63) (gv f.g64) (by omega) (by omega)
  have bk : ∀ {S : SState} {st1 : MachineState}, S ∈ [w944.S0, w944.S1] → Match (c944.envAt k g st.data) S st1.data → Same x (blks (Os (H i))) st.data.dmem st1.data.dmem (InLim (c944.envAt k g st.data) [(4, 0, 32)]) →
      Blk (Os (H (i + 4))) st1.data.dmem := fun hS hm hs ↦ halved (c := 4) (r := 70) hv h f.blk hm hs rfl f.g70 (by decide) (by omega) (m944 _ hS)
  refine h.at2.walk hp w944 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr (.inl ?_)), fun st1 hl ↦ .done _ (.inr (.inr ?_)), trivial⟩
  · have c1 := isT (nv_not q) hl.2.1.1
    refine ⟨_, HAt.toK h hv.ok (F944.good hv) hv.F hl e944 fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj) (bk (by simp) hl.1 hs), g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g63 := f.g63, g64 := f.g64, g65 := f.g65, g66 := ei, g70 := gp8 f.g38 ei, hi := by omega, hc := by omega }
  · have c1 := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have c2 := isT q1 hl.2.1.1
    have e : i + 4 = w := by omega
    have bk' := fun hS hm hs ↦ e ▸ bk (S := w944.S1) (st1 := st1) hS hm hs
    refine ⟨_, HAt.toK h hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e944e fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ rfl) (bk' (by simp) hl.1 hs), g61 := f.g61, h0 := h0, hw := hw }
  · have c1 := Decidable.not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have c2 := isF q1 hl.2.1.1
    refine ⟨i + 4, _, HAt.toK h hv.ok (F954.good hv) hv.F hl e944o fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ rfl) (bk (by simp) hl.1 hs), g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g65 := f.g65.trans (by rw [c1]), hi := by omega }

/-- **One node.** -/
theorem t954 (h : At c954 (blks (Os (H i))) (F954 v ob gp gc lp qb tp tc ts l K (Os (H i)) w i) g st) :
    Ev (fun st' ↦ (∃ g', At c954 (blks (Os (H (i + 1)))) (F954 v ob gp gc lp qb tp tc ts l K (Os (H (i + 1))) w (i + 1)) g' st') ∨ (S676) st') st := by
  have f := h.p
  have h0 := f.h0
  have hw := f.hw
  have hi := f.hi
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp f.blk kn_mem
  have ei : (Sym.bin .add .W64 (.lit 8) (.var 65)).eval (c954.envAt k g st.data) = at8 qb (i + 1) := (gq' f.g65).trans (by rw [show 8 + 8 * i = 8 * (i + 1) by omega])
  have q := addr_eq (E := c954.envAt k g st.data) (b := .var 62) ei f.g62 (by omega) (by omega)
  have bk : ∀ {st1 : MachineState}, Match (c954.envAt k g st.data) w954.S0 st1.data → Same x (blks (Os (H i))) st.data.dmem st1.data.dmem (InLim (c954.envAt k g st.data) [(4, 0, 8)]) → Blk (Os (H (i + 1))) st1.data.dmem := fun hm hs ↦
    halved (c := 1) (r := 65) hv h f.blk hm hs rfl f.g65 (by decide) (by omega) fun j hj t ht ↦ by obtain rfl : j = 0 := (by omega); exact m954 t ht
  refine h.at2.walk hp w954 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have c1 := isT (nv_not q) hl.2.1.1
    refine ⟨_, HAt.toK h hv.ok (F954.good hv) hv.F hl e954 fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ ChunkWalk.gOf_low (N := 54) (by decide) _ hj) (bk hl.1 hs), g61 := f.g61, h0 := h0, hw := hw, g62 := f.g62, g65 := ei, hi := by omega }
  · have c1 := Decidable.not_not.mp (isF (nv_not q) hl.2.1.1)
    have e : i + 1 = w := by omega
    have bk' := fun hm hs ↦ e ▸ bk (st1 := st1) hm hs
    refine ⟨_, HAt.toK h hv.ok (gd0 hv fun _ _ h ↦ h.toGh) hv.F hl e954e fun hs ↦ ?_⟩
    exact { toLd := f.toLd.keep' (fun j hj ↦ rfl) (bk' hl.1 hs), g61 := f.g61, h0 := h0, hw := hw }

theorem loop954 : ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState), w - i ≤ n → At c954 (blks (Os (H i))) (F954 v ob gp gc lp qb tp tc ts l K (Os (H i)) w i) g st → Ev (S676) st
  | 0, i, g, st, hn, h => by have := h.p.hi; omega
  | n + 1, i, g, st, hn, h => (t954 hp hv h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨g1, h1⟩ | h1
    · exact loop954 n (i + 1) g1 st1 (by omega) h1
    · exact .done _ h1

theorem loop944 : ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState), w - i ≤ n → At c944 (blks (Os (H i))) (F918 v ob gp gc lp qb tp tc ts l K (Os (H i)) 4 w i) g st → Ev (S676) st
  | 0, i, g, st, hn, h => by have := h.p.hi; omega
  | n + 1, i, g, st, hn, h => (t944 hp hv h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨g1, h1⟩ | h1 | ⟨j, g1, h1⟩
    · exact loop944 n (i + 4) g1 st1 (by omega) h1
    · exact .done _ h1
    · exact loop954 hp hv _ j g1 st1 (Nat.le_refl _) h1

theorem loop918 : ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState), w - i ≤ n → At c918 (blks (Os (H i))) (F918 v ob gp gc lp qb tp tc ts l K (Os (H i)) 16 w i) g st → Ev (S676) st
  | 0, i, g, st, hn, h => by have := h.p.hi; omega
  | n + 1, i, g, st, hn, h => (t918 hp hv h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨g1, h1⟩ | h1 | ⟨j, g1, h1⟩ | ⟨j, g1, h1⟩
    · exact loop918 n (i + 16) g1 st1 (by omega) h1
    · exact .done _ h1
    · exact loop954 hp hv _ j g1 st1 (Nat.le_refl _) h1
    · exact loop944 hp hv _ j g1 st1 (Nat.le_refl _) h1

/-- **The nodes become their parents.** -/
theorem halve (h : At c898 (blks (Os G)) (F898 v ob gp gc lp qb tp tc ts l K (Os G) w) g st) : Ev (S676) st :=
  (t898 hp hv h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨j, g1, h1⟩ | ⟨j, g1, h1⟩ | ⟨g1, h1⟩
    · exact loop954 hp hv _ j g1 st1 (Nat.le_refl _) h1
    · exact loop944 hp hv _ j g1 st1 (Nat.le_refl _) h1
    · exact loop918 hp hv _ 0 g1 st1 (Nat.le_refl _) h1

end

end

#guard_axioms halve

end ProverX64V3Clmul.Whir.LigeroOpen
