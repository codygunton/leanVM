module

public import ProverX64V3Clmul.Ntt.Deep.IpPool
public import ProverX64V3Clmul.Ntt.Transform.DpArgs
public import ProverX64V3Clmul.Ntt.Transform.DpPost
public import ProverX64V3Clmul.Ntt.Transform.HaPool
import ProverAsm.Heavy

/-!
# `transform`'s deep pass on the pool: the claims' code

- `ip_cases`: a byte that the claims read is in the frame, in the inputs or in the window, or it is in a GOT slot that
  the closure calls through.
- `Call.ip_far`: a byte of the inputs or of the window at `transform`'s entry. It is off the stack, the runtime, the GOT
  slots, the scratches, the pool's bytes and the sink's job. `JobOff.inputs` gives the last part.
- `Call.ip_shared`: what the deep pass's site needs of each byte that the claims read (`Call.IpByte`).
- `Call.ip_rsGot`: the job's regions hold no byte of a GOT slot.
- `Call.DeepSet.tramp`: the code of the claims (`TrampOk`) at the site of 1036, from the closure's proof (`ipTrampOk`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

public section

/-- A byte of the frame from `40` on, but the four bytes at `104`, is in none of the site's words. -/
theorem deep_inWr {B q : BitVec 64} (hnw : NoWrap B 632) (h40 : B.toNat + 40 ≤ q.toNat)
    (h104 : q.toNat < B.toNat + 104 ∨ B.toNat + 108 ≤ q.toNat) : ¬ deepSite.InWr B q := by
  have hB : B.toNat + 632 ≤ 2 ^ 64 := hnw
  rintro ⟨w, hw, hq⟩
  have hw : w ∈ [((0 : Nat), (8 : Nat)), (8, 8), (16, 8), (104, 4)] := hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · have hq : InRange (B + BitVec.ofNat 64 0) 8 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega
  · have hq : InRange (B + BitVec.ofNat 64 8) 8 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega
  · have hq : InRange (B + BitVec.ofNat 64 16) 8 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega
  · have hq : InRange (B + BitVec.ofNat 64 104) 4 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega

section
variable [Host] {Stp StpS : MachineState → Prop} {c : Call} {it ev tb : BitVec 64} {k kc ka kf kr N0 S Ss : Nat} {ls : Nat → BitVec 64 × Nat}
  {σ : RtState} {Bad : BitVec 64 → Prop} {q : BitVec 64}

omit [Host] in
/-- A slot of the frame from `40` on, off the four bytes at `104`. -/
theorem ip_slot (hnw : NoWrap c.fbase 632) {o n : Nat}
    (h : 40 ≤ o ∧ 0 < n ∧ o + n ≤ 632 ∧ (o + n ≤ 104 ∨ 108 ≤ o)) (hq : InRange (c.fr o) n q) :
    InRange c.fbase 632 q ∧ c.fbase.toNat + 40 ≤ q.toNat ∧
      (q.toNat < c.fbase.toNat + 104 ∨ c.fbase.toNat + 108 ≤ q.toNat) := by
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hnw
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hq : InRange (c.fbase + BitVec.ofNat 64 o) n q := hq
  rw [po_in h2 (by omega)] at hq
  refine ⟨?_, by omega, by omega⟩
  rw [NativeRustcX64.Sym.inRange_iff hnw]
  omega

/-- **Where a byte that the claims read is.** -/
theorem ip_cases (hnw : NoWrap c.fbase 632) (hq : InRegions (c.ipArgs ev tb).rs q) :
    (InRange c.fbase 632 q ∧ c.fbase.toNat + 40 ≤ q.toNat ∧
      (q.toNat < c.fbase.toNat + 104 ∨ c.fbase.toNat + 108 ≤ q.toNat)) ∨
      InRegions (c.ipIn ev tb) q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · simp only [Call.ipArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    rotate_right 3
    · exact .inr (.inl ⟨_, List.mem_append_left _ List.mem_cons_self, hq⟩)
    · exact .inr (.inl ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩)
    · exact .inr (.inr hq)
    all_goals
      refine .inl (ip_slot hnw ⟨Nat.le_of_ble_eq_true rfl, Nat.zero_lt_succ _, Nat.le_of_ble_eq_true rfl, ?_⟩ hq)
      first
      | exact .inl (Nat.le_of_ble_eq_true rfl)
      | exact .inr (Nat.le_of_ble_eq_true rfl)
  · exact .inr (.inl ⟨r, List.mem_append_right _ hr, hq⟩)

/-- **A byte of the inputs or of the window at the entry.** -/
theorem Call.ip_far (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hin : c.InlShared it) (hso : c.SinkOff it) (ht : c.ScratchTls it)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hq : InRegions (c.ipIn ev tb) q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    (¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q) ∧
      ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧ (c.m0.dmem.get? q).isSome ∧
      ¬ JobByte c.J c.H c.m0.dmem q ∧ ¬ c.j.Fresh q := by
  have hjo := hP.2.2.2.2.2.2.1
  obtain ⟨ev', tb', hN', -, -, hI⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  have inp : InRegions (c.inRs ev tb) q → ¬ JobByte c.J c.H c.m0.dmem q ∧ ¬ c.j.Fresh q →
      (¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q) ∧
        ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧ (c.m0.dmem.get? q).isSome ∧
        ¬ JobByte c.J c.H c.m0.dmem q ∧ ¬ c.j.Fresh q := fun hr hj => by
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hI q hr
    exact ⟨⟨h1, h2, h3, h4⟩, (hp.input_pool hN hr).1, h7, hj⟩
  rcases hq with ⟨r, hr, hq⟩ | hq
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hjo.slot q hq
        obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, hsl, -⟩ := hp.pre
        exact ⟨⟨h1, h2, h3, h4⟩, h5, BarFix.mapped hsl.1.1 hq, fun hx => hx.elim (hso.slot q hq) h6, h7⟩
      · exact ⟨⟨ht.stack q hq, ht.own q hq, ht.got q hq, ht.scr q hq⟩, ht.pool q hq, BarFix.mapped ht.index.1 hq,
          hjo.inputs ev tb hN q ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩⟩
    · exact inp ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hq⟩
        (hjo.inputs ev tb hN q ⟨r, List.mem_append_left _ hr, hq⟩)
  · exact inp ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩ ⟨hp.window_job hq, hfr q hq⟩

/-- **The job's regions hold no byte of a GOT slot**: the frame's words are on the stack, the others are inputs or the
window. -/
theorem Call.ip_rsGot (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hin : c.InlShared it) (ht : c.ScratchTls it) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hq : InRegions (c.ipArgs ev tb).rs q) : GotApart q 1 := by
  have hRt : RtPre c.rt c.S c.σ c.m0 := hp.pre.2.2.1
  obtain ⟨ev', tb', hN', -, -, hI⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  rcases ip_cases hp.fr_nw hq with ⟨hf, -, -⟩ | ⟨r, hr, hq⟩ | hq
  · have hst := hp.fr_stk hf
    exact fun l hl i hi hx => hRt.2.2.2.2.2 l hl i hi (by
      rw [← BarFix.one hx] at hst
      exact hst)
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hP.2.2.2.2.2.2.1.slot q hq).2.2.1
      · exact ht.got q hq
    · exact (hI q ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hq⟩).2.2.1
  · exact (hI q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩).2.2.1

/-- **Each byte that the claims read, at the entry.** -/
theorem Call.ip_shared (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hin : c.InlShared it) (hso : c.SinkOff it) (ht : c.ScratchTls it)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) (hq : (c.ipArgs ev tb).R q) : c.IpByte q := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have hRt : RtPre c.rt c.S c.σ c.m0 := hp.pre.2.2.1
  have hsh : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q →
      ¬ scratchRet c.m0 c.S q ∧ GotApart q 1 := by
    obtain ⟨-, rs, _, -, -, hSA⟩ := hp.sharedApart
    exact fun q h => ⟨(hSA.2.2.2.1 q h).1, (hSA.2.2.2.1 q h).2.2.1⟩
  rcases hq with hq | ⟨l, hl, hq⟩
  · rcases ip_cases hp.fr_nw hq with ⟨hf, h40, -⟩ | hq
    · -- the frame
      have hst := hp.fr_stk hf
      have hlt := hf
      rw [NativeRustcX64.Sym.inRange_iff hp.fr_nw] at hlt
      exact {
        stk := fun _ => ⟨h40, hlt.2⟩
        own := hRt.2.2.2.1 q hst
        scr := fun hx => hs.scr q hx hst
        pool := fun hx => (hsh q hx).1 hst
        some := hp.stk_some hst
        job := (S0.stk q hst).2
        fresh := (S0.stk q hst).1
        got := .inl fun l hl i hi hx => hRt.2.2.2.2.2 l hl i hi (by
          rw [← BarFix.one hx] at hst
          exact hst) }
    · obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := Call.ip_far hp hP hin hso ht hfr hN hq
      exact ⟨fun hx => absurd hx h1, h2, h4, h5, h6, h7, h8, .inl h3⟩
  · -- a GOT slot
    have hsym : l ∈ runtimeSyms := by
      simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
    have hi : (q - gotAddr l).toNat < 8 := hq
    have e := ProverAsm.Runtime.eq_add_of_inRange hq
    have hng : ¬ GotApart q 1 := fun ha => ha l hsym _ hi (by
      rw [← e]
      exact BarFix.self q)
    obtain ⟨hw, -, hown⟩ := hRt.2.2.2.2.1.1 l hsym
    have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
    exact {
      stk := fun hx => absurd (by rwa [← e]) (hRt.2.2.2.2.2 l hsym _ hi)
      own := by
        have h := hown _ hi
        rwa [← e] at h
      scr := fun ⟨r, hr, hx⟩ => hng <| by
        obtain ⟨i, hi', hr⟩ := List.mem_flatMap.mp hr
        have hi' := List.mem_range.mp hi'
        have sub : ∀ {a : BitVec 64} {n : Nat}, GotApart a n → InRange a n q → GotApart q 1 := fun h hx l hl i hi h1 =>
          h l hl i hi (by rwa [BarFix.one h1])
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sub (hPR.2.1 i hi').1 hx
        · obtain rfl := List.mem_singleton.mp hr
          have h0 : 0 < 64 * (c.sc.lines i).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
          exact sub (hRt.2.2.2.2.1.2.1 _ ((hPR.1.2.2.2.1 i hi').2.1 (by omega))) hx
      pool := fun hx => hng (hsh q hx).2
      some := BarFix.mapped hw.1 hq
      job := fun hx => hng (S0.job q hx).1.2.1
      fresh := hP.2.2.2.2.2.2.1.got l hsym q hq
      got := .inr ⟨l, hl, hq⟩ }

/-- **The code of the deep pass's claims**: `DeepPass::in_place`'s closure at each legal place of the claims' stacks. -/
theorem Call.DeepSet.tramp {s : MachineData} (h : c.DeepSet it ls σ s) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hsh : c.OffShared it) (hs : c.PubShared it)
    (hv : c.VtOff it deepInPlaceVtableLabel) (hin : c.InlShared it) (hso : c.SinkOff it) (hti : c.ScratchTls it)
    (hw0 : c.a.w ≠ 0) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kc)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hnull : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hnl : c.a.numNtts ≤ 4096)
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (hS : S + drainFrame + 624 ≤ c.S) (h1 : Ss + 160 ≤ S)
    (h2 : c.rt.budget + 288 ≤ S) (h3 : c.rt.budget + N0 + 208 ≤ S) (hT : 2 ≤ c.T) :
    c.TrampAt Stp deepSite it k S Ss ls σ s.dmem Bad := by
  refine ⟨_, ProverX64V3Clmul.Runtime.ReservePcsSeg.growCause.mono hnull, ?_⟩
  intro m o E stk mem D En hB Pl Loc P e1 e2 e3 e4 e5 e6 e7 e8 J r hlen hwords Q steps l0 short stop hstop
  have X := (h.sinkAt hp hP hsh hin hs hv hT).site
  obtain ⟨ev, tb, hN, -, -, -⟩ := hp.inputs hin
  have hb : ∀ q, (c.ipArgs ev tb).R q → c.IpByte q := fun q hq => Call.ip_shared hp hP hs hin hso hti hfr hN hq
  -- a byte of the frame, of the inputs or of the window at `drain`'s entry
  have fr : ∀ q, InRange c.fbase 632 q → c.fbase.toNat + 40 ≤ q.toNat →
      (q.toNat < c.fbase.toNat + 104 ∨ c.fbase.toNat + 108 ≤ q.toNat) → c.Free S ls σ s.dmem m q := fun q hq h40 h104 =>
    E.free_frame X hp hs hS hq (by omega) (deep_inWr hp.fr_nw h40 h104)
  have far : ∀ q, InRegions (c.ipIn ev tb) q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      c.Free S ls σ s.dmem m q := fun q hq => by
    obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, -⟩ := Call.ip_far hp hP hin hso hti hfr hN hq
    exact E.free_of X deepSite_ok hp hs hS a1 a2 a3 a4 a5 a6
  have use : ∀ q, c.Free S ls σ s.dmem m q → (¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q) ∧
      D.mem.get? q = s.dmem.get? q := fun q f => f.disp E X deepSite_ok hp hs hv rfl En Pl
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  refine ⟨_, @ProverX64V3Clmul.Ntt.Deep.ipTrampOk (Host.because short) _ _ _ _ _ _ _ _ _ _ _ (J.because short stop) _ _ _ _ ((Call.ip_at (it := it) hp hP h.lt hw0 hti hN hk hka hkf hkr hL
    (En.ok Pl) hB hnl hnull rfl (Nat.le_refl _) rfl rfl rfl rfl rfl e1 e2 e3 e4 e5 e6 e7 e8 h1 h2 h3
    (fun w hw => ⟨(Pl.room w hw).1, (Pl.room w hw).2.1⟩)
    (fun q hq => E.stacks_off hp hS hBad (fun q hq => (hP.1 q hq).1) rfl Pl hq) hb
    (fun q hq => Call.ip_rsGot hp hP hin hti hN hq) (fun q hq => ?_) (fun q hq => ?_)
    (h.env.keep fun i h40 hi h104 => ?_) (h.rows.keep fun q hq => (use q (far q (.inr hq))).2)
    (E.heap_disp X deepSite_ok hp hS hC S0 h.job rfl Pl)).because short stop hstop) (r.because short stop) hlen hwords⟩
  · -- the bytes that the claims read, for the dispatch
    rcases hq with hq | ⟨l, hl, hq⟩
    · have f : c.Free S ls σ s.dmem m q := by
        rcases ip_cases hp.fr_nw hq with ⟨a1, a2, a3⟩ | hq
        · exact fr q a1 a2 a3
        · exact far q hq
      obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := use q f
      exact ⟨a1, a2, a3, a4, fun w hw hx => f.off.2.2 w hw (.inl hx)⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := got_byte En hB Pl E.rtAt.2.2 hl hq
      exact ⟨a1, a2, fun hx => a3 (src_iff.1 hx), a4, a5⟩
  · exact ((use q (far q (.inl hq))).2).trans (h.late.ip_in hp hP hin hso hti hN hb hq)
  · have hB2 : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
    have e : (c.fbase + BitVec.ofNat 64 i).toNat = c.fbase.toNat + i := po_add (by omega)
    exact (use (c.fbase + BitVec.ofNat 64 i) (fr _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
      (by rw [e]; omega) (by rw [e]; omega))).2

end

end

#guard_axioms ip_cases
#guard_axioms Call.ip_far
#guard_axioms Call.ip_shared
#guard_axioms Call.DeepSet.tramp

end ProverX64V3Clmul.Ntt.Transform
