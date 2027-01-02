module

public import ProverX64V3Clmul.Whir.Project.Body.Setup
public import ProverX64V3Clmul.Whir.Project.Flush.Run
public import ProverAsm.Model.Whir.StackOpen.ProjectSweep

/-!
# The closure of `Terms::project`: a call of `flush`

`HAt.flush`: from a walk's leaf at a call of `flush` with the projection in the five blocks, the next cut with the flushed projection. The cut's regions are none of the bytes that `flush` writes.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverAsm.Model.Whir.StackOpen (Projection flush_fields flush_sigmas pend rows)
open ProverAsm.Field.Lanes (tab0 tab1)

public section

theorem cst731 : (".LCPI731_0", red16 ++ red16, 32) ∈ consts := by unfold consts; simp
theorem tab731 : ∀ j < 4, ∀ i < 8, (red16 ++ red16).getD (8 * j + i) 0 = NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (if j % 2 = 0 then tab0 else tab1)) i := by decide +kernel

/-- The pending fold's elements. -/
def foldOf (P : Projection) (i : Nat) : E := ((P.folds.getD 0 none).getD #[]).getD i 0

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {A B : Cut2} {new : List (BitVec 64 × Nat)}
  {P' : (Nat → BitVec 64) → MachineData → Prop} {F : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {d d' : MachineData} {P : Projection}

/-- **The projection is what `flush` takes.** -/
theorem Pj.arg (h : Pj y t b P d.dmem) (hp : Hp x new d) (hs : ∀ c ∈ five y t b, c ∈ new) (hsep : (b.f, 1544) ≠ (b.m, 24) ∧ (b.f, 1544) ≠ (b.s, 1536) ∧ (b.m, 24) ≠ (b.s, 1536)) :
    Flush.Arg new b.f b.m b.s (P.folds.getD 0 none).isSome (foldOf P) (P.masses.getD 0 0) (fun i ↦ P.sigmas.getD i 0) d.dmem := by
  have w : ∀ {c : BitVec 64 × Nat}, 0 < c.2 → Part c c.1 c.2 := Part.whole
  have hf := hs (b.f, 1544) (by simp [five])
  have hm := hs (b.m, 24) (by simp [five])
  have hq := hs (b.s, 1536) (by simp [five])
  have wf := w (c := (b.f, 1544)) (by show 0 < 1544; decide)
  have wm := w (c := (b.m, 24)) (by show 0 < 24; decide)
  have ws := w (c := (b.s, 1536)) (by show 0 < 1536; decide)
  refine ⟨⟨_, hf, wf⟩, ⟨_, hm, wm⟩, ⟨_, hq, ws⟩, hp.apart hf hm hsep.1 wf wm, hp.apart hf hq hsep.2.1 wf ws, hp.apart hm hq hsep.2.2 wm ws, h.ft, fun hb ↦ ?_, h.m, h.s⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hb
  exact (h.fv a ha).congr fun i _ ↦ by rw [foldOf, ha]; rfl

omit [Host] in
/-- **The flushed projection**, from what `flush` leaves. -/
theorem Pj.flushed (h : Pj y t b P d.dmem) (hr : Flush.Res b.f b.m b.s (P.folds.getD 0 none).isSome (foldOf P) (P.masses.getD 0 0) (fun i ↦ P.sigmas.getD i 0) d'.dmem)
    (hq : ∀ i < 24 * (y.P * Body.len y t), d'.dmem.get? (b.q + BitVec.ofNat 64 i) = d.dmem.get? (b.q + BitVec.ofNat 64 i))
    (hd : ∀ i < 32 * y.P, d'.dmem.get? (b.d + BitVec.ofNat 64 i) = d.dmem.get? (b.d + BitVec.ofNat 64 i)) : Pj y t b P.flush d'.dmem := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := flush_fields P
  refine ⟨f1.trans h.start, f2.trans h.len, by rw [f3]; exact h.qs, f5.trans h.ss, by rw [f4]; exact h.ds, f6.trans h.fs, f7.trans h.ms, by rw [f3]; exact h.q.same hq,
    hr.sums.congr fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi e he ↦ ?_, by rw [f8]; exact hr.tag, fun a ha ↦ (by rw [f8] at ha; cases ha), hr.mass.congr fun _ _ ↦ f9 0⟩
  · have := flush_sigmas P 1 (by rw [h.ss]; rfl) h.fs 0 i (by decide) hi
    rw [Nat.zero_mul, Nat.zero_add] at this
    rw [this]
    congr 1
    unfold pend foldOf
    cases P.folds.getD 0 none <;> rfl
  · rw [f4]
    exact (h.dt i hi).same fun u hu ↦ by rw [shift_add]; exact hd _ (by omega)
  · rw [f4] at he
    exact (h.dv i hi e he).same fun u hu ↦ by rw [shift_add]; exact hd _ (by omega)

/-- **A call of `flush`** inside a segment. -/
theorem HAt.flush (T : Tk x k kf ka kd y t o) (h : HAt x k A new F g st) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basis5flush" i)) (hs : S.reg .rsp = some (.ptr 0 0))
    (h1 : NativeRustcX64.reg st1.data .rdi = b.f) (h2 : NativeRustcX64.reg st1.data .rsi = 1) (h3 : NativeRustcX64.reg st1.data .rdx = b.m) (h4 : NativeRustcX64.reg st1.data .rcx = 1)
    (h5 : NativeRustcX64.reg st1.data .r8 = b.s) (h6 : NativeRustcX64.reg st1.data .r9 = 64) (hfive : ∀ c ∈ five y t b, c ∈ new)
    (hsep : (five y t b).Pairwise (· ≠ ·)) (hp1 : Hp x new st1.data) (hj : Pj y t b P st1.data.dmem) (hi : B.i = i) {lim : List (Nat × Nat × Nat)}
    (hok : callC 11984 [] [] A B S lim [(0, 0, 8)] = true) (hoff : ∀ q, Flush.Wf b.f b.m b.s q → ∀ r b n, r ≠ 0 → (A.regions g)[r]? = some (b, n) → ¬ InRange b n q) (hG : Good x k B new P')
    (hP : ∀ d2 : MachineData, Hp x new d2 → Left x new st1.data.dmem d2.dmem (fun q ↦ InRange (rspOf st1.data) 8 q ∨ Flush.Wf b.f b.m b.s q) → Pj y t b P.flush d2.dmem →
      P' (gC [] [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (x.c.tr (new ++ x.old)) (fun st2 ↦ HAt x k B new P' (gC [] [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hx := T.ok
  have hroom := T.room
  have hr := h.rsp hm hs
  have hrsp := hx.rsp
  obtain ⟨hpc1, hra⟩ := hpc
  have he : Kraken.Labels.label! "_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basis5flush" = Host.addrOf kf := T.pf.label (j := 0) rfl
  simp only [five, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil] at hsep
  obtain ⟨⟨s1, s2, s3, s4⟩, ⟨s5, s6, s7⟩, ⟨s8, s9⟩, s10⟩ := hsep
  have harg := hj.arg hp1 hfive ⟨Ne.symm s1, s6, s3⟩
  have hxs : Ok (x.sub st1.data 1904 fun _ ↦ False) := hx.callSub hp1 hr (by rw [T.F]; omega) (by decide) (by simp)
  have hps : Hp (x.sub st1.data 1904 fun _ ↦ False) new st1.data := Hp.callSub hx hp1 hr (by simp)
  have hcst := T.inm.regs (addrOf ".LCPI731_0", red16 ++ red16) (List.mem_append_right _ (List.mem_map_of_mem (f := fun c : Label × List UInt8 × Nat ↦ (addrOf c.1, c.2.1)) cst731))
  have htab : In x.Rd (addrOf ".LCPI731_0") 32 := regIn T.inm T.rd (o := (addrOf ".LCPI731_0", red16 ++ red16))
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun c : Label × List UInt8 × Nat ↦ (addrOf c.1, c.2.1)) cst731)) (by show 0 < (red16 ++ red16).length; decide)
  have hgot := T.got "memcpy" (by simp)
  have hC : Flush.Cst (x.sub st1.data 1904 fun _ ↦ False) :=
    { got := hgot.1
      gotW := hgot.2.same fun u hu ↦ hp1.read hx (hgot.1.2.2 u hu)
      tab := htab
      tabA := T.inm.aligned _ cst731
      tabW := fun j hj u hu ↦ by
        rw [shift_add, ← tab731 j hj u hu, List.getD_eq_getElem _ _ (show 8 * j + u < (red16 ++ red16).length by show _ < 32; omega)]
        exact (hp1.read hx (htab.2.2 _ (by omega))).trans (hcst.2 _ _) }
  have hrun := Flush.flush_run (x := x.sub st1.data 1904 fun _ ↦ False) hxs rfl hC (by show x.c.rt.budget + 1904 ≤ x.S1 - x.F; rw [T.F]; omega) T.pf hps harg h1 h2 h3 h4 h5 h6
  have e1 : st1 = ⟨st1.data, Host.addrOf kf⟩ := by obtain ⟨m, pc⟩ := st1; simp only at hpc1; rw [hpc1, he]
  rw [e1]
  refine Eventually.monoR hrun fun st2 ⟨r1, r2, r3, r4, r5, r6⟩ ↦ ?_
  have hV : ∀ c ∈ new, ∀ q, InRange c.1 c.2 q → ¬ Flush.Wf b.f b.m b.s q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun c hc q hq hn ↦ r5 q (.inr (.inr ⟨c, hc, hq⟩)) hn
  have hE0 := Eff.callSub hx hp1 hr (W := fun _ ↦ False) (by simp) r4 r3 hV
  have hE : Eff x new new st1.data st2.data fun q ↦ InRange (rspOf st1.data) 8 q ∨ Flush.Wf b.f b.m b.s q :=
    { hE0 with same := fun q hq hn ↦ hE0.same q hq fun h ↦ hn (h.imp_right fun h ↦ h.resolve_left id) }
  have mf := hfive (b.f, 1544) (by simp [five])
  have mm := hfive (b.m, 24) (by simp [five])
  have ms := hfive (b.s, 1536) (by simp [five])
  have mq := hfive (b.q, 24 * (y.P * Body.len y t)) (by simp [five])
  have md := hfive (b.d, 32 * y.P) (by simp [five])
  have hwf := hp1.noWrap mf
  have hWb : ∀ q, Flush.Wf b.f b.m b.s q → InRange b.f 1544 q ∨ InRange b.m 24 q ∨ InRange b.s 1536 q := fun q hq ↦ hq.imp_left fun h ↦ by
    have hwf : NoWrap b.f 1544 := hwf
    rw [inRange_iff (by unfold NoWrap at hwf; omega)] at h; rw [inRange_iff hwf]; omega
  have hWn : ∀ q, Flush.Wf b.f b.m b.s q → ∃ c ∈ new, InRange c.1 c.2 q := fun q hq ↦ by
    rcases hWb q hq with h | h | h
    exacts [⟨_, mf, h⟩, ⟨_, mm, h⟩, ⟨_, ms, h⟩]
  have hfb := hx.fb h.at2.fixed
  have hr2 := hx.room
  rw [T.F] at hfb hr2 hr
  have hr' : (rspOf st1.data).toNat = (rspOf x.m0).toNat - 11984 := by rw [hr, ChunkWalk.toNat_sub (by omega)]
  refine h.retAt hx hm hra hi (by rw [T.F]; exact hok) (fun _ h ↦ h) h.regs (fun q hq ↦ ?_) ⟨r1, r2, hE⟩ hG fun hp2 _ hl ↦ hP _ hp2 hl (hj.flushed r6 (fun i hi ↦ ?_) fun i hi ↦ ?_)
  · rcases hq with hq | hq
    · obtain ⟨-, hl⟩ := callC_leaf hok
      have e0 : (A.envAt k g st.data).regions[0]? = some (g 17, x.F + 8) := by show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl
      rw [inRange_iff (by omega)] at hq
      exact .inl ⟨_, List.mem_singleton_self _, _, _, e0, by simp only; omega, by simp only; omega⟩
    · obtain ⟨c, hc, hq'⟩ := hWn q hq
      have hoff' := hx.blk_off (hp1.byte hc hq').2
      exact .inr ⟨fun h' ↦ hoff'.1 (hx.fr h'), hoff'.2.2, hoff q hq⟩
  · have hq := sub_range (hp1.noWrap mq) hi
    refine hV _ mq _ hq fun h ↦ ?_
    rcases hWb _ h with h | h | h
    exacts [hp1.ne mf mq s7 h hq, hp1.ne mm mq s4 h hq, hp1.ne ms mq s10 h hq]
  · have hq := sub_range (hp1.noWrap md) hi
    refine hV _ md _ hq fun h ↦ ?_
    rcases hWb _ h with h | h | h
    exacts [hp1.ne mf md s5 h hq, hp1.ne mm md s2 h hq, hp1.ne md ms s8 hq h]

end

end ProverX64V3Clmul.Whir.Project.Body

#guard_axioms ProverX64V3Clmul.Whir.Project.Body.HAt.flush
