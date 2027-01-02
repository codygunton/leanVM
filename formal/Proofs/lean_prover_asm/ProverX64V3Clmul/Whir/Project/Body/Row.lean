module

public import ProverX64V3Clmul.Whir.Project.Body.Sweeps
public import ProverX64V3Clmul.Whir.Project.Body.Setup2
public import ProverX64V3Clmul.Whir.Project.Body.FlushCall
public import ProverX64V3Clmul.Whir.Project.Body.RustAlloc
import all ProverX64V3Clmul.Whir.Project.Body.Checks3
import all ProverX64V3Clmul.Whir.Project.Body.RustAlloc

/-!
# The closure of `Terms::project`: the row's block

`row`: after the sweeps the row is asked for by `__rust_alloc` and cleared, and the last pending fold is flushed: `AtRow`, where the finish begins.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

/-- **Where the finish begins**: the flushed projection `P` and the cleared row. -/
structure AtRow [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (P : Projection) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gh : Gh y t o b g
  pj : Pj y t b P d.dmem
  row : Els d.dmem b.r y.nT fun _ ↦ 0

/-- The sizes of a projection's arrays. -/
structure Sizes (y : Project.Lay) (t : Nat) (P : Projection) : Prop where
  start : P.start = lo y t
  len : P.len = Body.len y t
  qs : P.q.size = y.P * Body.len y t
  ss : P.sigmas.size = 64
  ds : P.dots.size = y.P
  fs : P.folds.size = 1
  ms : P.masses.size = 1

/-- The projection as facts about single blocks. -/
def pjF (y : Project.Lay) (t : Nat) (b : Pt) (P : Projection) : List ((BitVec 64 × Nat) × (DataMem → Prop)) :=
  [((b.q, 24 * (y.P * len y t)), fun d ↦ Els d b.q (y.P * len y t) fun i ↦ P.q.getD i 0), ((b.s, 1536), fun d ↦ Els d b.s 64 fun i ↦ P.sigmas.getD i 0),
    ((b.d, 32 * y.P), fun d ↦ (∀ i < y.P, W8 d (b.d + BitVec.ofNat 64 (32 * i)) (if (P.dots.getD i none).isSome then 1#64 else 0#64)) ∧
      ∀ i < y.P, ∀ e, P.dots.getD i none = some e → Els d (b.d + BitVec.ofNat 64 (32 * i + 8)) 1 fun _ ↦ e),
    ((b.f, 1544), fun d ↦ W8 d b.f (if (P.folds.getD 0 none).isSome then 1#64 else 0#64) ∧ ∀ a, P.folds.getD 0 none = some a → Els d (b.f + 8#64) 64 fun i ↦ a.getD i 0),
    ((b.m, 24), fun d ↦ Els d b.m 1 fun _ ↦ P.masses.getD 0 0)]

end

public section

theorem e4007c : callC 11984 [] [(.rax, 75)] c4007 c4033 (RustAlloc.calm W4007.S1) [] [] = true ∧ (RustAlloc.calm W4007.S1).reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r4007 : W4007.S1.reg .rdi = some (sz24 53) := by decide +kernel

theorem On.els {p p' : BitVec 64} {n N a : Nat} {f : Nat → E} (hw : NoWrap p N) (ha : a + 24 * n ≤ N) (e : p' = p + BitVec.ofNat 64 a) : On (p, N) fun d ↦ Els d p' n f := fun _ _ hs h ↦
  h.same fun i hi ↦ by rw [e, shift_add]; exact hs _ (sub_range hw (by omega))

section
variable {y : Project.Lay} {t : Nat} {b : Pt} {P : Projection} {new : List (BitVec 64 × Nat)}

theorem Pj.sizes {d : DataMem} (h : Pj y t b P d) : Sizes y t P := ⟨h.start, h.len, h.qs, h.ss, h.ds, h.fs, h.ms⟩

theorem Pj.facts {d : DataMem} (h : Pj y t b P d) (hw : ∀ c ∈ five y t b, NoWrap c.1 c.2) (hs : ∀ c ∈ five y t b, c ∈ new) : Body.Facts new (pjF y t b P) d := by
  have z : ∀ p : BitVec 64, p = p + BitVec.ofNat 64 0 := fun p ↦ (BitVec.add_zero _).symm
  have w1 := hw (b.q, 24 * (y.P * Body.len y t)) (by simp [five])
  have w2 := hw (b.s, 1536) (by simp [five])
  have w3 := hw (b.d, 32 * y.P) (by simp [five])
  have w4 := hw (b.f, 1544) (by simp [five])
  have w5 := hw (b.m, 24) (by simp [five])
  refine .cons (.cons (.cons (.cons (.cons .nil ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
  · exact hs _ (by simp [five])
  · exact On.els (a := 0) w5 (by omega) (z _)
  · exact h.m
  · exact hs _ (by simp [five])
  · exact fun d d' hs h ↦ ⟨On.w8 w4 (by show 8 ≤ 1544; decide) d d' hs h.1, fun a ha ↦ On.els (a := 8) w4 (by omega) rfl d d' hs (h.2 a ha)⟩
  · exact ⟨h.ft, h.fv⟩
  · exact hs _ (by simp [five])
  · exact fun d d' hs h ↦ ⟨fun i hi ↦ (h.1 i hi).same fun u hu ↦ by rw [shift_add]; exact hs _ (sub_range w3 (by omega)),
      fun i hi e he ↦ On.els (a := 32 * i + 8) w3 (by omega) rfl d d' hs (h.2 i hi e he)⟩
  · exact ⟨h.dt, h.dv⟩
  · exact hs _ (by simp [five])
  · exact On.els (a := 0) w2 (by omega) (z _)
  · exact h.s
  · exact hs _ (by simp [five])
  · exact On.els (a := 0) w1 (by omega) (z _)
  · exact h.q

theorem Pj.of_facts {d : DataMem} (hz : Sizes y t P) (h : Body.Facts new (pjF y t b P) d) : Pj y t b P d := by
  have H := h.h
  simp only [pjF, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at H
  obtain ⟨h1, h2, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := H
  exact ⟨hz.start, hz.len, hz.qs, hz.ss, hz.ds, hz.fs, hz.ms, h1, h2, h3, h4, h5, h6, h7⟩

end

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {new : List (BitVec 64 × Nat)}
  {g : Nat → BitVec 64} {st : MachineState} {P : Projection}

/-- The blocks are different. -/
theorem Hp.pairwise_ne {d : MachineData} (h : Hp x new d) : new.Pairwise (· ≠ ·) :=
  h.sep.imp_of_mem fun {c c'} hc _ h' e ↦ by
    subst e
    have hq : InRange c.1 c.2 (c.1 + BitVec.ofNat 64 0) := inRange_lt (h.blk c hc).pos
    exact h' _ hq hq

/-- What `flush` writes of the blocks. -/
theorem wf_blocks {d : MachineData} (hp : Hp x new d) (hs : ∀ c ∈ five y t b, c ∈ new) {q : BitVec 64} (h : Flush.Wf b.f b.m b.s q) : ∃ c ∈ five y t b, InRange c.1 c.2 q := by
  rcases h with h | h | h
  · have hwf : NoWrap b.f 1544 := hp.noWrap (hs (b.f, 1544) (by simp [five]))
    refine ⟨(b.f, 1544), by simp [five], ?_⟩
    rw [inRange_iff (by unfold NoWrap at hwf; omega)] at h
    exact (inRange_iff hwf).2 (by omega)
  · exact ⟨(b.m, 24), by simp [five], h⟩
  · exact ⟨(b.s, 1536), by simp [five], h⟩

/-- **The row.** -/
theorem row (T : Tk x k kf ka kd y t o) {N : Nat} (h : HAt x k c4007 (five y t b) (AtP y t o b P) g st)
    (hnext : ∀ p g' st', HAt x k c4114 ((p, 24 * y.nT) :: five y t b) (AtRow y t o { b with r := p } P.flush) g' st' → x.c.Go N ((p, 24 * y.nT) :: five y t b ++ x.old) st') :
    x.c.Go (N + 1) (five y t b ++ x.old) st := by
  have n := T.nums
  have v := h.p.1.nv n
  have pr := n.prods
  have hx := T.ok
  have hroom := T.room
  have hT1 : 192 ≤ y.nT := by have := n.nT; omega
  have hT2 : y.nT < 2 ^ 58 + 192 := by have := n.nT; have := n.rg; omega
  have hz := h.p.2.sizes
  have hmem : ∀ q ∈ pjF y t b P, q.1 ∈ five y t b := by simp [pjF, five]
  refine go_call (h.walk T.ok T.pc W4007 ⟨trivial, rfl, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st1 hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩)
  · have := cond_nb hl.2.1.1 (by nums v pr; omega)
    nums_at v pr at this; omega
  swap
  · have := cond_nb hl.2.1.1 (by nums v pr; omega)
    nums_at v pr at this; omega
  obtain ⟨hm, -, hpc, hra⟩ := hl
  have hr := h.rsp hm e4007.2.1
  obtain ⟨hp1, hs1⟩ := h.leaf hx hm (lim := []) (by rw [T.F]; exact (callC_leaf e4007.1).1) (by simp)
  have hrdi : (NativeRustcX64.reg st1.data .rdi).toNat = 24 * y.nT := by
    rw [show NativeRustcX64.reg st1.data .rdi = _ from hm.regs .rdi _ r4007]
    exact sz24_eval v.v53 (by omega)
  have hgot := T.got "malloc" (by simp)
  have he : Kraken.Labels.label! "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc" = Host.addrOf ka := T.pa.label (j := 0) rfl
  have e1 : st1 = ⟨st1.data, Host.addrOf ka⟩ := by obtain ⟨m, pc⟩ := st1; simp only at hpc; rw [hpc, he]
  rw [e1]
  refine (RustAlloc.rust_alloc_jump hx (by rw [T.F]; omega) hp1 hr ⟨hgot.1, hgot.2.same fun u hu ↦ hp1.read hx (hgot.1.2.2 u hu)⟩ T.pa (hm.regs .rsi _ e4007.2.2.2) (by rw [hrdi]; omega)).monoR
    fun st2 ⟨q1, q2, q3, q4⟩ ↦ .inr ?_
  have hm2 := RustAlloc.calm_match hm q2 q3 q4
  have hF1 : Body.Facts (five y t b) (pjF y t b P) st2.data.dmem := by
    rw [q2]
    exact (h.p.2.facts (fun c hc ↦ h.hp.noWrap hc) fun _ h ↦ h).keep (fun _ h ↦ h) fun q hq ↦ hs1 q hq (by rintro ⟨_, h, _⟩; cases h)
  have hra2 : retOf st2.data = Host.addrOf (k + 4033) := by rw [← hra]; unfold retOf; rw [q2, show rspOf st2.data = rspOf st1.data from q4 .rsp (by decide)]
  refine HAt.alloc (h := h) (b := b) (u := fun p' ↦ { b with r := p' }) T hm2 ⟨q1, hra2⟩ e4007c.2 (n := 24 * y.nT) ((congrArg BitVec.toNat (q4 .rdi (by decide))).trans hrdi) (by omega) rfl
    e4007c.1 (h.p.1.loop rfl rfl) (by decide) ?_ (L.cut_shape _ _ _ _ _ _ _ _ _) rfl hF1 ?_ ?_
  · intro p' i h1 h2
    by_cases h : i = 75
    · subst h; rfl
    · rw [ite_eq_right h]; exact G_r h
  · intro g' st2 h2 h0
    have z : g' 75 = 0 := h2.p 75 (by decide) (by decide)
    have nz : (!(nullS 75).eval (c4033.envAt k g' st2.data)) ≠ true := fun h ↦ nullF (A := c4033) (st := st2) (by simpa using h) z
    refine HAt.refused T h2 h2.p (by decide) h0 W4033 ⟨trivial, trivial, trivial, trivial, trivial⟩ (L.cut_shape _ _ _ _ _ _ _ _ _) rfl N4017 rfl rN.2.2.2.2.2 ?_
    exact ⟨.inr fun h ↦ nz h.2.1, .inr fun h ↦ nz h.2.2.1, .inr fun h ↦ nz h.2.2.1, .inl ⟨n4033, rfl⟩, trivial⟩
  intro p g1 st3 h3 p0 _
  have v3 := h3.p.1.nv n
  have g75 : g1 75 = p := h3.p.1 75 (by decide) (by decide)
  have hbl : (p, 24 * y.nT) ∈ (p, 24 * y.nT) :: five y t b := List.mem_cons_self ..
  have hne : ∀ q ∈ pjF y t b P, q.1 ≠ (p, 24 * y.nT) := fun q hq ↦ Hp.newest h3.hp _ (hmem q hq)
  have into : Eventually (x.c.tr ((p, 24 * y.nT) :: five y t b ++ x.old))
      (FillAt x k y t o { b with r := p } ((p, 24 * y.nT) :: five y t b) (Body.Facts ((p, 24 * y.nT) :: five y t b) (pjF y t b P)) p y.nT c4066 c4090 c4102) st3 := by
    refine h3.walk T.ok T.pc W4033 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have := cond_nb hl.2.1.1 (by nums v3 pr; omega)
      nums_at v3 pr at this; omega
    · have := cond_nb hl.2.1.1 (by nums v3 pr; omega)
      nums_at v3 pr at this; omega
    · exact .done _ (fillR.in8 T h3 h3.p.1 h3.p.2 hbl hl e4033 g75 (by omega) (by rw [v4033.1]; exact cntA_eval v3.v53 (by omega)) (by rw [v4033.2]; exact cntB_eval v3.v53 (by omega)))
    · have h : (!(nullS 75).eval (c4033.envAt k g1 st3.data)) = false := hl.2.1.1
      exact absurd (g75.symm.trans (nullT (A := c4033) (st := st3) (by simpa using h))) p0
  have whole : Eventually (x.c.tr ((p, 24 * y.nT) :: five y t b ++ x.old))
      (fun st6 ↦ ∃ g6, HAt x k c4114 ((p, 24 * y.nT) :: five y t b) (AtRow y t o { b with r := p } P.flush) g6 st6) st3 := ?_
  · exact go_run (whole.monoR fun st6 ⟨g6, h6⟩ ↦ .inr (hnext p g6 st6 h6))
  refine into.bindR fun st4 hF ↦ (fillR.fill T hbl (by omega) (fun d d' hq hs ↦ hq.step h3.hp hbl hne hs) hF).bindR fun st5 ⟨g5, h5⟩ ↦ ?_
  refine h5.walk T.ok T.pc W4102 ⟨rfl, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hp5, hF5⟩ := HAt.last (z := 3) T fillR.sE h5 (by omega) hbl hne fillR.sz hl.1 e4102.1 z4102
  have gh := h5.p.1
  have hpne := Hp.pairwise_ne hp5
  have hj5 : Pj y t { b with r := p } P st'.data.dmem := Pj.of_facts (b := { b with r := p }) hz ⟨fun q hq ↦ hF5.on q (List.mem_cons_of_mem _ hq), fun q hq ↦ hF5.mem q (List.mem_cons_of_mem _ hq),
    fun q hq ↦ hF5.h q (List.mem_cons_of_mem _ hq)⟩
  have g73 := gh 73 (by decide) (by decide)
  have g74 := gh 74 (by decide) (by decide)
  have g71 := gh 71 (by decide) (by decide)
  have hm5 := hl.1
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7⟩ := e4102
  have mem5 : ∀ c ∈ five y t b, c ∈ (p, 24 * y.nT) :: five y t b := fun c hc ↦ List.mem_cons_of_mem _ hc
  have hWn := fun q ↦ wf_blocks (b := b) hp5 mem5 (q := q)
  refine (HAt.flush (b := { b with r := p }) (B := c4114) (P' := AtRow y t o { b with r := p } P.flush) T h5 hm5 hl.2.2 a1 ((hm5.regs .rdi _ a2).trans g73) (hm5.regs .rsi _ a3) ((hm5.regs .rdx _ a4).trans g74)
    (hm5.regs .rcx _ a5) ((hm5.regs .r8 _ a6).trans g71) (hm5.regs .r9 _ a7) mem5 (List.pairwise_cons.mp hpne).2 hp5 hj5 rfl e4102.1 (fun q hq ↦ ?_)
    (T.good0 (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ ⟨_, h.gh⟩) fun d2 hp2 hleft hj2 ↦ ⟨gh.loop rfl rfl, hj2, ?_⟩).monoR fun st6 h6 ↦ ⟨_, h6⟩
  · obtain ⟨c, hc, hq'⟩ := hWn q hq
    refine (HAt.offRegs T (h := h5) fillR.sE ⟨c, mem5 c hc, hq'⟩ fun h' ↦ ?_).2.2
    have hpart : Bl ((p, 24 * y.nT) :: five y t b) (p + BitVec.ofNat 64 (24 * (y.nT - 1))) 24 := Bl.part hbl (by show 24 * (y.nT - 1) + 24 ≤ 24 * y.nT; omega) (by decide)
    rw [h5.p.2.1] at h'
    obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff (Bl.byte h5.hp hpart).1).1 h').1 ((inRange_iff (Bl.byte h5.hp hpart).1).1 h').2
    rw [shift_add] at hq'
    exact h5.hp.ne (mem5 c hc) hbl (Hp.newest h5.hp c hc) hq' (sub_range (h5.hp.noWrap hbl) (by show _ < 24 * y.nT; omega))
  · have hzr : Zf p 24 3 y.nT st'.data.dmem := hF5.h _ (List.mem_cons_self ..)
    refine Els.of_zf (On.zf (hp5.noWrap hbl) (by decide) _ _ (fun q hq ↦ hleft q (.inr (.inr (.inr ⟨_, hbl, hq⟩))) fun h ↦ ?_) hzr)
    rcases h with h | h
    · have hr5 := h5.rsp hm5 a1
      have hrs := hx.rsp
      have hrm := hx.room
      rw [T.F] at hr5 hrm
      have hr' : (rspOf st'.data).toNat = (rspOf x.m0).toNat - 11984 := by rw [hr5, ChunkWalk.toNat_sub (by omega)]
      rw [inRange_iff (by omega)] at h
      exact (hx.blk_off (hp5.byte hbl hq).2).1 ((hx.scrR q).2 (by omega))
    · obtain ⟨c, hc, hq'⟩ := hWn q h
      exact hp5.ne (mem5 c hc) hbl (Hp.newest hp5 c hc) hq' hq

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.row
