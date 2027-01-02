module

public import ProverX64V3Clmul.Whir.Project.Body.FinRow
public import ProverX64V3Clmul.Whir.Project.Body.FinTail
public import ProverX64V3Clmul.Whir.Project.Body.Drop
public import ProverX64V3Clmul.Whir.Project.Body.Tramp
public import ProverX64V3Clmul.Whir.Project.Body.PatRun
public import ProverX64V3Clmul.Whir.Project.Body.RingRun
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: the finish, and the job's claims

- `drop`: the projection's five blocks are freed. `ret`: the row's `Vec` goes to the caller's place, and the closure returns.
- `finish`: the whole finish. `projectClaims`: **each claim of the job has its confined walk** (`ProjectClaims`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Project.Body.Fin
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

namespace Fin

/-- The capacities, the places and the blocks of the projection's `Vec`s, in the order of the drop. -/
def dCp (y : Project.Lay) (t i : Nat) : BitVec 64 := [BitVec.ofNat 64 (y.P * len y t), 64, BitVec.ofNat 64 y.P, 1, 1].getD i 0
def dCs (y : Project.Lay) (t : Nat) (b : Pt) (i : Nat) : BitVec 64 × Nat := [(b.q, 24 * (y.P * len y t)), (b.s, 1536), (b.d, 32 * y.P), (b.f, 1544), (b.m, 24)].getD i (0, 0)

end Fin

end

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {R : Array E} {g : Nat → BitVec 64} {st : MachineState}

namespace Fin

omit [Host] in
theorem w4675 : writesWithin E4675.S0 [(0, 0, 8)] = true ∧ writesWithin E4675.S0 [(0, 0, 11984)] = true ∧ (wN.all fun w ↦ c4675.words.contains w) = true ∧ openOk c4680p c4680 [] [] = true := by decide +kernel

omit [Host] in
/-- The blocks that are left. -/
theorem left_r {r m f d s q : BitVec 64 × Nat} {cs : Nat → BitVec 64 × Nat} (h : [r, m, f, d, s, q].Pairwise (· ≠ ·)) (e0 : cs 0 = q) (e1 : cs 1 = s) (e2 : cs 2 = d) (e3 : cs 3 = f) (e4 : cs 4 = m) :
    Drop.left [r, m, f, d, s, q] cs 5 = [r] ∧ ∀ i < 5, cs i ∈ Drop.left [r, m, f, d, s, q] cs i := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at h
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, f1⟩ := h
  have l1 : Drop.left [r, m, f, d, s, q] cs 1 = [r, m, f, d, s] := by
    show List.erase [r, m, f, d, s, q] (cs 0) = _
    rw [e0]; simp [a5, b4, c3, d2, f1]
  have l2 : Drop.left [r, m, f, d, s, q] cs 2 = [r, m, f, d] := by
    show List.erase (Drop.left [r, m, f, d, s, q] cs 1) (cs 1) = _
    rw [l1, e1]; simp [a4, b3, c2, d1]
  have l3 : Drop.left [r, m, f, d, s, q] cs 3 = [r, m, f] := by
    show List.erase (Drop.left [r, m, f, d, s, q] cs 2) (cs 2) = _
    rw [l2, e2]; simp [a3, b2, c1]
  have l4 : Drop.left [r, m, f, d, s, q] cs 4 = [r, m] := by
    show List.erase (Drop.left [r, m, f, d, s, q] cs 3) (cs 3) = _
    rw [l3, e3]; simp [a2, b1]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · show List.erase (Drop.left [r, m, f, d, s, q] cs 4) (cs 4) = _
    rw [l4, e4]; simp [a1]
  · interval_cases i
    · rw [e0]; show q ∈ [r, m, f, d, s, q]; simp
    · rw [e1, l1]; simp
    · rw [e2, l2]; simp
    · rw [e3, l3]; simp
    · rw [e4, l4]; simp

omit [Host] in
theorem nz {n : Nat} (h0 : 0 < n) (h1 : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0 := fun h ↦ by
  have := congrArg BitVec.toNat h
  rw [toNat_ofNat_of h1] at this
  exact absurd this (Nat.pos_iff_ne_zero.mp h0)

/-- **The drop**: what is left is the row's block. -/
theorem drop (T : Tk x k kf ka kd y t o) (H : HAt x k c4675 (six y t b) (AtF y t o b Q R) g st) {N : Nat}
    (hnext : ∀ g' st', HAt x k c4680p [(b.r, 24 * y.nT)] (fun g d ↦ Gh y t o b g ∧ Els d.dmem b.r y.nT fun i ↦ R.getD i 0) g' st' → x.c.Go N ((b.r, 24 * y.nT) :: x.old) st') :
    x.c.Go (N + 5) (six y t b ++ x.old) st := by
  have A := H.p
  have n := T.nums
  have n1 := n.P0
  have n2 := n.lohi
  have n3 := n.hiB
  have n5 := n.PB
  have hl : 0 < len y t ∧ len y t ≤ nB y := by unfold len; omega
  have hPl : y.P * len y t < 2 ^ 58 := Nat.lt_of_le_of_lt (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl.2) n5
  have hPl0 : 0 < y.P * len y t := Nat.mul_pos n1 hl.1
  have hPs : y.P < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hl.1) hPl
  have hroom := T.room
  have gv : ∀ v, 18 ≤ v → v < 93 → g v = G y t o b v := A.gh
  refine Walk.go_run (H.walk T.ok T.pc E4675 ⟨rfl, trivial⟩ ⟨fun st1 hl' ↦ .done _ (.inr ?_), trivial⟩)
  obtain ⟨r1, r2, r3⟩ := g4675
  obtain ⟨w1, w2, w3⟩ := fr_range T (a := 528) (n := 120) (by decide) (by decide)
  have hs := H.leaf T.ok hl'.1 (lim := []) (by rw [T.F]; exact w4675.2.1) (by simp)
  have f0 : (c4675.envAt k g st.data).base 0 = x.fb := (rs_base H.regs.fr).trans H.fbase
  have wd : ∀ (a : Nat) (v : Sym) (u : BitVec 64), (⟨0, a, 8, v⟩ : Write) ∈ c4675.words → v.eval (c4675.envAt k g st.data) = u → 8 ≤ a → a + 8 ≤ 11984 → W8 st1.data.dmem (x.fb + BitVec.ofNat 64 a) u := fun a v u hw hv h8 ha i hi ↦ by
    rw [shift_add, H.frameB T.ok hl'.1 w4675.1 (by rw [T.F]; omega) fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      rw [ite_eq_left rfl]; right; show 8 ≤ _; omega]
    have := H.word hw i hi
    rw [hv, f0] at this; exact this
  have mw : ∀ w ∈ wN, w ∈ c4675.words := fun w h ↦ List.contains_iff_mem.mp (List.all_eq_true.mp w4675.2.2.1 w h)
  obtain ⟨hleft, hcs⟩ := left_r (cs := dCs y t b) (Hp.pairwise_ne H.hp) rfl rfl rfl rfl rfl
  have hw : ∀ p ∈ [(528, Sym.var 65), (536, .var 70), (552, .lit 64), (560, .var 71), (576, .var 31), (584, .var 72), (600, .lit 1), (608, .var 73), (624, .lit 1), (632, .var 74)], (⟨0, p.1, 8, p.2⟩ : Write) ∈ wN := by decide +kernel
  have ad : ∀ {i : Nat} {v : BitVec 64}, W8 st1.data.dmem (x.fb + BitVec.ofNat 64 (528 + i)) v → W8 st1.data.dmem (x.fb + BitVec.ofNat 64 528 + BitVec.ofNat 64 i) v := fun h ↦ by rw [shift_add]; exact h
  have kpH : Hp x [(b.r, 24 * y.nT)] st.data := Drop.Hp.sub H.hp (by simp [six])
  refine Drop.HAt.drop (B := c4680p) (cp := dCp y t) (pt := fun i ↦ (dCs y t b i).1) (cs := dCs y t b) (s := x.fb + BitVec.ofNat 64 528) (σ := []) (lim := [])
    (P' := fun g d ↦ Gh y t o b g ∧ Els d.dmem b.r y.nT fun i ↦ R.getD i 0) H T.ok hl'.1 hl'.2.2 r1 hs.1 (by rw [T.F]; omega) T.pd (T.got "free" (by simp))
    ((hl'.1.regs .rdi _ r2).trans (congrArg (· + BitVec.ofInt 64 528) f0)) w1 w2 ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ (fun _ _ ↦ rfl) hcs ?_ rfl (by rw [T.F]; exact r3) ?_ ?_ ?_
  · interval_cases i
    · exact ⟨ad (wd 528 _ _ (mw _ (hw (528, .var 65) (by simp))) (gv 65 (by decide) (by decide)) (by decide) (by decide)), nz hPl0 (by omega)⟩
    · exact ⟨ad (wd 552 _ _ (mw _ (hw (552, .lit 64) (by simp))) rfl (by decide) (by decide)), nz (n := 64) (by decide) (by decide)⟩
    · exact ⟨ad (wd 576 _ _ (mw _ (hw (576, .var 31) (by simp))) (gv 31 (by decide) (by decide)) (by decide) (by decide)), nz n1 (by omega)⟩
    · exact ⟨ad (wd 600 _ _ (mw _ (hw (600, .lit 1) (by simp))) rfl (by decide) (by decide)), nz (n := 1) (by decide) (by decide)⟩
    · exact ⟨ad (wd 624 _ _ (mw _ (hw (624, .lit 1) (by simp))) rfl (by decide) (by decide)), nz (n := 1) (by decide) (by decide)⟩
  · interval_cases i
    · exact ad (wd 536 _ _ (mw _ (hw (536, .var 70) (by simp))) (gv 70 (by decide) (by decide)) (by decide) (by decide))
    · exact ad (wd 560 _ _ (mw _ (hw (560, .var 71) (by simp))) (gv 71 (by decide) (by decide)) (by decide) (by decide))
    · exact ad (wd 584 _ _ (mw _ (hw (584, .var 72) (by simp))) (gv 72 (by decide) (by decide)) (by decide) (by decide))
    · exact ad (wd 608 _ _ (mw _ (hw (608, .var 73) (by simp))) (gv 73 (by decide) (by decide)) (by decide) (by decide))
    · exact ad (wd 632 _ _ (mw _ (hw (632, .var 74) (by simp))) (gv 74 (by decide) (by decide)) (by decide) (by decide))
  · rw [show Drop.left (six y t b) (dCs y t b) 5 = _ from hleft]
    exact T.regs A.gh (W := c4675.words) ⟨rfl, rfl, rfl, rfl, rfl⟩ kpH (by simp) (by simp) List.Pairwise.nil
  · exact gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.1
  · rw [show Drop.left (six y t b) (dCs y t b) 5 = _ from hleft]
    refine fun d2 _ hk ↦ ⟨A.gh, fun i hi l h3 ↦ (A.row i hi l h3).same fun u hu ↦ ?_⟩
    have hm : (b.r, 24 * y.nT) ∈ six y t b := mem_r
    have hin : InRange b.r (24 * y.nT) (b.r + BitVec.ofNat 64 (24 * i + 8 * l + u)) := (Part.whole (c := (b.r, 24 * y.nT)) (by show 0 < 24 * y.nT; omega)).in_ (by omega)
    have hoff := T.ok.blk_off (H.hp.byte hm hin).2
    rw [shift_add]
    refine (hk _ (.inr (.inr (.inr ⟨_, List.mem_singleton_self _, hin⟩))) fun h ↦ hoff.1 ((T.ok.scrR _).2 ?_)).trans (hs.2 _ (.inr (.inr ⟨_, hm, hin⟩)) fun h ↦ (lim_none h).elim)
    have h1 := T.ok.rsp
    have h2 := T.ok.room
    have e : (rspOf st1.data).toNat = (rspOf x.m0).toNat - 11984 := by rw [H.rsp hl'.1 r1, T.F, toNat_sub (by omega)]
    rw [inRange_iff (by omega)] at h
    omega
  · intro st2 H2
    rw [show Drop.left (six y t b) (dCs y t b) 5 = _ from hleft] at H2 ⊢
    exact hnext _ st2 H2

omit [Host] in
theorem k4680 : wok E4680.S0 33 0 = true ∧ wok E4680.S0 33 8 = true ∧ wok E4680.S0 33 16 = true ∧ wat E4680.S0 33 0 = .var 53 ∧ wat E4680.S0 33 8 = .var 75 ∧ wat E4680.S0 33 16 = .var 53 := by decide +kernel

/-- **The return** with the row. -/
theorem ret (T : Tk x k kf ka kd y t o) (hW : In x.Wr o 24) (hR : R.size = y.nT) (H : HAt x k c4680p [(b.r, 24 * y.nT)] (fun g d ↦ Gh y t o b g ∧ Els d.dmem b.r y.nT fun i ↦ R.getD i 0) g st) (he : R = y.row t) :
    Eventually (x.c.tr ([(b.r, 24 * y.nT)] ++ x.old)) (Done x y t o b.r) st := by
  have n := T.nums
  have n4 := n.rg
  have n5 := n.nT
  have hG : Good x k c4680 [(b.r, 24 * y.nT)] (fun g d ↦ Gh y t o b g ∧ Els d.dmem b.r y.nT fun i ↦ R.getD i 0) := fun g d A hp ↦ by
    have e22 : g 22 = o := A.1 22 (by decide) (by decide)
    refine ⟨T.regsW (W := []) (rd := []) (ow := [(22, 24)]) A.1 ⟨rfl, rfl, rfl, rfl, rfl⟩ hp (by simp) (fun p hp ↦ .inl ?_) (List.pairwise_singleton _ _),
      ali_ok (al := [(.var 22, 33, 0)]) A.1 rfl rfl fun q hq ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hp
      show In x.Wr (g 22) 24; rw [e22]; exact hW
    · obtain rfl := List.mem_singleton.mp hq
      show g 22 = (c4680.envAt k g d).base 33 + 0#64
      rw [BitVec.add_zero]; exact (rs_base (p := (22, 24)) rfl).symm
  obtain ⟨g1, H1⟩ := H.opens T.ok [] [] (fun _ ↦ 0) w4675.2.2.2 hG (fun g' hg ↦ by rw [show g' = g from funext fun j ↦ by rw [hg, ite_eq_right List.not_mem_nil]]; exact H.p)
    (fun _ _ _ _ h ↦ absurd h List.not_mem_nil)
  have A := H1.p
  have V := A.1.nv n
  have v53 := V.v53
  refine H1.walk T.ok T.pc E4680 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, trivial⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := H1.leave (lim := [(33, 0, 24)]) T.ok hl.1 hl.2.2 (by rw [T.F]; exact g4680) (by decide +kernel)
  have hb := env_reg (k := k) (d := st.data) (A := c4680) (r := 33) (p := (22, 24)) (g := g1) rfl (A.1 22 (by decide) (by decide))
  have wr : ∀ a, a + 8 ≤ 24 → a % 8 = 0 → wok E4680.S0 33 a = true → W8 st'.data.dmem (o + BitVec.ofNat 64 a) ((wat E4680.S0 33 a).eval (c4680.envAt k g1 st.data)) := fun a h1 h2 h3 ↦
    wrote8 hl.1 hb h1 h2 (by decide +kernel) h3
  have row : Els st'.data.dmem b.r y.nT fun i ↦ R.getD i 0 := fun i hi l hl' ↦ (A.2 i hi l hl').same fun u hu ↦ by
    have hm : (b.r, 24 * y.nT) ∈ [(b.r, 24 * y.nT)] := List.mem_singleton_self _
    have hin : InRange b.r (24 * y.nT) (b.r + BitVec.ofNat 64 (24 * i + 8 * l + u)) := (Part.whole (c := (b.r, 24 * y.nT)) (by show 0 < 24 * y.nT; omega)).in_ (by omega)
    rw [shift_add]
    refine d5 _ (.inr (.inr ⟨_, hm, hin⟩)) fun h ↦ ?_
    have := lim_one (k := k) (d := st.data) (A := c4680) (r := 33) (p := (22, 24)) (g := g1) rfl (A.1 22 (by decide) (by decide)) hW.1 h
    obtain ⟨j, hj, e⟩ := addr_of_range ((inRange_iff hW.1).1 this).1 ((inRange_iff hW.1).1 this).2
    exact (T.ok.blk_off (H1.hp.byte hm hin).2).2.1 (e ▸ hW.2.2 j hj)
  have hz : (y.row t).size = y.nT := by rw [← he]; exact hR
  have e53 : (c4680.envAt k g1 st.data).vars 53 = BitVec.ofNat 64 y.nT := A.1 53 (by decide) (by decide)
  have e75 : (c4680.envAt k g1 st.data).vars 75 = b.r := A.1 75 (by decide) (by decide)
  have hn : (BitVec.ofNat 64 y.nT).toNat = y.nT := toNat_ofNat_of (by omega)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k4680
  have r0 := (wr 0 (by decide) (by decide) k1).wordAt
  have r8 := (wr 8 (by decide) (by decide) k2).wordAt
  have r16 := (wr 16 (by decide) (by decide) k3).wordAt
  rw [k4, show Sym.eval _ (.var 53) = _ from e53, hn] at r0
  rw [k5, show Sym.eval _ (.var 75) = _ from e75] at r8
  rw [k6, show Sym.eval _ (.var 53) = _ from e53, hn] at r16
  refine ⟨d1, d2, d3, d4, ?_, r8, ?_, fun i hi ↦ ?_⟩
  · rw [hz]; exact r0
  · rw [hz]; exact r16
  · rw [hz] at hi
    have hj : i / 24 < y.nT := by omega
    have := row (i / 24) hj (i % 24 / 8) (by omega) (i % 24 % 8) (by omega)
    rw [shift_add, show 24 * (i / 24) + 8 * (i % 24 / 8) + i % 24 % 8 = i by omega] at this
    rw [this, he, byte_toBytes _ (by omega)]

end Fin

/-- **The finish.** -/
theorem finish (T : Tk x k kf ka kd y t o) : Finish x k y t o := fun hW N b g st H hnext ↦ by
  obtain ⟨nL, hS⟩ := T.sh
  refine Walk.go_run (((Fin.head T H).bindR fun _ ⟨_, H1⟩ ↦ (pats T y.P 0 _ _ rfl H1).bindR fun _ ⟨_, H2⟩ ↦ ring_all T H2).monoR fun st1 ⟨g1, H1⟩ ↦ .inr ?_)
  have n := T.nums
  have hs : (prS y t (nS y t)).flush.sigmas.size = 64 := H1.p.pj.ss
  have he : rowR y (prS y t (nS y t)).flush 192 = y.row t := by
    rw [row_eq n hS.low, finish_rows rfl hS.rings hs]; rfl
  exact Fin.drop T H1 fun g2 st2 H2 ↦ Walk.go_run ((Fin.ret T hW H1.p.sz H2 he).monoR fun st3 h3 ↦ .inr (hnext st3 h3))

/-- **The claims of the job of `Terms::project`.** -/
theorem projectClaims : ProjectClaims := Tramp.claims_of fun _ _ _ _ _ _ _ _ T ↦ ⟨patterns T T.nums, rings T T.nums, finish T⟩

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.projectClaims
