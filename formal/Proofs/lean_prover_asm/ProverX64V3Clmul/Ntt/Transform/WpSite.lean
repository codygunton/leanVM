module

public import ProverX64V3Clmul.Ntt.Transform.WpSetup
public import ProverX64V3Clmul.Ntt.Transform.WpLate
public import ProverX64V3Clmul.Ntt.Transform.PoPass
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcCall
import ProverAsm.Heavy

/-!
# `transform`: the pool's site of a pass whose source is in the window

`winSite s` is `passSite` for the pass from the layer `s`: the same code, a task for each residue. `Call.wPool_site`
proves `PoolSite` from the cut at 619, in the record between two passes. `Call.WGaN.genv` is the closure's environment
in the frame, and `Call.wInv` its invariant.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

/-- **The site of the gathered pass from the layer `s`**, its source in the window. -/
def winSite (s : Nat) : PubSite :=
  { passSite with
    tasks := fun c => c.stepAt s
    regs0 := fun c R => (R .r12).toNat = c.gAt s
    regs := fun c R => R .rbp = BitVec.ofNat 64 (2 ^ 63) ∧ (R .r12).toNat = c.gAt s }

/-- **The pass's job**: its environment in the frame, its vtable, a task for each residue. -/
def Call.winJob [Kraken.Labels] (c : Call) (s : Nat) : Job := (winSite s).job c

/-- The closure's kind of source: the window's first block (`inP`), or its replicas. -/
def winKind : Bool → SrcKind
  | true => .inPlace
  | false => .replicas

instance (inP : Bool) : (winKind inP).Win := by
  cases inP
  · exact inferInstanceAs (SrcKind.Win .replicas)
  · exact inferInstanceAs (SrcKind.Win .inPlace)

/-- **The pass's job as the closure's proof names it**, its table's buffers at `ev` and `tb`. -/
def Call.wjob [Kraken.Labels] (c : Call) (s : Nat) (inP : Bool) (ev tb : BitVec 64) (stream : Bool) :
    GJob (winKind inP) where
  gp := c.gpAt s
  msg := #[]
  msgPtr := 0#64
  len := 0
  nLanes := 0
  stream := stream
  env := c.fr 216
  pass := c.fr 328
  win := c.a.win
  ntt := reg c.m0 .rsi
  basep := c.fr 88
  w := c.a.w
  ev := ev
  tb := tb

end

public section

/-- The job's source is the pass's. -/
theorem Call.wjob_src [Kraken.Labels] (c : Call) (s : Nat) (inP : Bool) (ev tb : BitVec 64) (stream : Bool) :
    (c.wjob s inP ev tb stream).src = winSrc inP := by
  cases inP <;> rfl

/-- The offsets of a pass's words, the source in the window. -/
theorem gpass_offW (gp : ProverAsm.Model.Ntt.Gathered) (inP stream : Bool) :
    ∀ x ∈ gpassWords gp (winSrc inP) stream, x.1 % 8 = 0 ∧ x.1 / 8 < 24 := by
  intro x hx
  have hm : x.1 ∈ (gpassWords gp (winSrc inP) stream).map (·.1) := List.mem_map_of_mem hx
  have he : (gpassWords gp (winSrc inP) stream).map (·.1) = [0, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144,
      152, 160, 168, 176, 184, 32] := by
    cases inP <;> rfl
  rw [he] at hm
  exact (by decide : ∀ y ∈ [0, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 32],
    y % 8 = 0 ∧ y / 8 < 24) _ hm

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {s : Nat} {inP : Bool} {R : BitVec 64 → Prop}
  {σ : RtState} {ls : Nat → BitVec 64 × Nat}

/-- A step of the domain has at most `2 ^ 62` tasks. -/
theorem Pre.stepAt_le (hp : Pre c) (s : Nat) : c.stepAt s ≤ 2 ^ 62 := by
  have h1 := hp.num_dom
  have h2 := hp.num_pos
  have h3 : 2 ^ (c.a.N - s - c.gAt s) ≤ 2 ^ c.a.N := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 2 ^ c.a.N ≤ c.a.numNtts * 2 ^ c.a.N := Nat.le_mul_of_pos_left _ h2
  exact Nat.le_trans h3 (Nat.le_trans h4 h1)

/-- **The site is one of the pool's dispatches.** -/
theorem winSite_ok (s : Nat) : (winSite s).Ok where
  env := passSite_ok.env
  vt := passSite_ok.vt
  tasks := fun _ hp => hp.stepAt_le s
  wr := passSite_ok.wr
  slot := passSite_ok.slot
  lock := passSite_ok.lock
  opened := fun _ E R h0 h => by
    have h : ∀ y ∈ [(Reg64.rbp, Sym.lit 9223372036854775808), (.r12, .reg .r12)], R y.1 = y.2.eval E := h
    have h1 : R .rbp = BitVec.ofNat 64 9223372036854775808 := h _ List.mem_cons_self
    have h2 : R .r12 = E.regs .r12 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨h1.trans po_bit, ?_⟩
    rw [h2]
    exact h0
  noRd := passSite_ok.noRd
  noWr := passSite_ok.noWr
  check := passSite_ok.check
  fixed := passSite_ok.fixed
  pool := passSite_ok.pool
  saved := passSite_ok.saved
  regs := fun _ R R' hs h => by
    have hs : ∀ r ∈ [Reg64.rbp, .r12], R' r = R r := hs
    have h2 : R' .r12 = R .r12 := hs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨(hs _ List.mem_cons_self).trans h.1, ?_⟩
    rw [h2]
    exact h.2
  known := fun _ _ h r n hn => by
    have hn : passSite.known.lookup r = some n := hn
    rw [pass_known] at hn
    split at hn
    · rename_i hr
      cases hn
      rw [hr]
      exact h.1
    · cases hn
  wait := passSite_ok.wait
  after := passSite_ok.after
  last := passSite_ok.last
  lockO := passSite_ok.lockO
  flag := passSite_ok.flag

/-! ## The frame's words -/

/-- **A word of the frame that a cut knows.** -/
theorem at2_word {B : Cut2} (hBr : B.rs = gaRs) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g st (rtRel R)) {o : Nat} {v : Sym}
    (hw : (⟨0, o, 8, v⟩ : Write) ∈ B.words) {x : BitVec 64} (hx : v.eval (B.envAt k g st.data) = x) :
    UsizeAt st.data.dmem (c.fr o) x.toNat := by
  obtain ⟨h17, -⟩ := fixed_vals hA
  have b0 : (B.envAt k g st.data).base 0 = g 17 :=
    Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => ?_
  have h : st.data.dmem.get? ((B.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + i)) =
      some (NativeRustcX64.Sym.byteOf (v.eval (B.envAt k g st.data)) i) := hA.m.known ⟨0, o, 8, v⟩ hw i hi
  rw [b0, h17, hx] at h
  unfold Call.fr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h

/-- **The window's record and words** between two passes. -/
theorem Call.LateP.window {d : DataMem} (h : c.LateP it σ ls d) (hp : Pre c) (hin : c.InlShared it) :
    WindowAt d c.a.win c.a.w (c.a.windowRows * c.a.numNtts) c.a.numNtts c.a.firstRow := by
  obtain ⟨_, _, -, -, ⟨w0, w8, w16, w24, w32, hnw, hal, hmw⟩, -⟩ := hp.args
  obtain ⟨ev, tb, hN, -, -, -⟩ := hp.inputs hin
  have same : ∀ i < windowBytes, d.get? (c.a.win + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.a.win + BitVec.ofNat 64 i) :=
    fun i hi => by
      have hq : InRange c.a.win windowBytes (c.a.win + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_ofLt hi
      exact h.same hp (hp.input_far hin hN ⟨(c.a.win, windowBytes), List.mem_append_left _ List.mem_cons_self, hq⟩
        fun hw => hp.window_apart hN hw (.inl rfl) hq)
  have word : ∀ {o v : Nat}, o + 8 ≤ windowBytes → UsizeAt c.m0.dmem (off c.a.win o) v → UsizeAt d (off c.a.win o) v :=
    fun ho hu => ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => by
      show d.get? (c.a.win + BitVec.ofNat 64 _ + BitVec.ofNat 64 i) = _
      rw [show off c.a.win _ = c.a.win + BitVec.ofNat 64 _ from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact same _ (by omega)
  have h0 : UsizeAt d (off c.a.win 0) c.a.w.toNat := word (by decide) (by
    rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _]
    exact w0)
  rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _] at h0
  refine ⟨h0, word (by decide) w8, word (by decide) w16, word (by decide) w24, fun i hi => ?_, hnw, hal, fun i hi => ?_⟩
  · have hi1 : i < 1 := hi
    have e := w32 i hi
    rw [← e]
    refine congrArg Option.isSome ?_
    show d.get? (c.a.win + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.a.win + BitVec.ofNat 64 32 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by rw [show windowBytes = 40 from rfl]; omega)
  · exact h.core.kept _ (hp.window_quiet hin (ProverAsm.Runtime.inRange_ofLt hi)).1 (hmw i hi)

/-- **The closure's environment** at a cut past the dispatch's head. -/
theorem Call.WGaN.genv {B : Cut2} (hp : Pre c) (hin : c.InlShared it) (hBr : B.rs = gaRs)
    (hBw : ∀ w ∈ passW, w ∈ B.words) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g st (rtRel R))
    (hN : c.WGaN it s inP g st.data) (hL : c.LateP it σ ls st.data.dmem) :
    ∃ stream, (stream = true → c.a.w.toNat % 64 = 0 ∧ c.a.numNtts % 8 = 0) ∧ GEnvAt st.data.dmem (c.fr 216) (c.fr 328)
      c.a.win (reg c.m0 .rsi) (c.fr 88) c.a.w (c.gpAt s) (winSrc inP) stream := by
  obtain ⟨hw, stream, hst, hal, hpw⟩ := hN.words
  obtain ⟨_, _, -, hrdx, -⟩ := hp.args
  obtain ⟨h17, -⟩ := fixed_vals hA
  have b0 : (B.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))).trans h17
  have b1 : (B.envAt k g st.data).base 1 = c.a.win :=
    (Env.base_eq (regions_at (j := Reg64.rdx.idx) (n := 33) (by rw [hBr]; rfl))).trans
      ((hA.fixed.regs .rdx).trans hrdx)
  have b2 : (B.envAt k g st.data).base 2 = reg c.m0 .rsi :=
    (Env.base_eq (regions_at (j := Reg64.rsi.idx) (n := 48) (by rw [hBr]; rfl))).trans (hA.fixed.regs .rsi)
  have z : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := fun a => BitVec.add_zero a
  have e0 : (Sym.ptr 0 328).eval (B.envAt k g st.data) = c.fr 328 := by
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 328 = _
    rw [b0]
    rfl
  have e1 : (Sym.ptr 1 0).eval (B.envAt k g st.data) = c.a.win := by
    show (B.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [b1, z]
  have e2 : (Sym.ptr 2 0).eval (B.envAt k g st.data) = reg c.m0 .rsi := by
    show (B.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
    rw [b2, z]
  have e3 : (Sym.ptr 0 88).eval (B.envAt k g st.data) = c.fr 88 := by
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 88 = _
    rw [b0]
    rfl
  have m216 : (⟨0, 216, 8, .ptr 0 328⟩ : Write) ∈ passW := by decide +kernel
  have m224 : (⟨0, 224, 8, .ptr 1 0⟩ : Write) ∈ passW := by decide +kernel
  have m232 : (⟨0, 232, 8, .ptr 2 0⟩ : Write) ∈ passW := by decide +kernel
  have m240 : (⟨0, 240, 8, .ptr 0 88⟩ : Write) ∈ passW := by decide +kernel
  have m88 : (⟨0, 88, 8, .var 100⟩ : Write) ∈ passW := by decide +kernel
  have m520 : (⟨0, 520, 1, .var 131⟩ : Write) ∈ passW := by decide +kernel
  refine ⟨stream, hal, at2_word hBr hA (hBw _ m216) e0, ?_, ?_, ?_, at2_word hBr hA (hBw _ m88) hw, fun x hx => ?_,
    fun i hi => ?_, hL.window hp hin⟩
  · rw [Call.fr_off]
    exact at2_word hBr hA (hBw _ m224) e1
  · rw [Call.fr_off]
    exact at2_word hBr hA (hBw _ m232) e2
  · rw [Call.fr_off]
    exact at2_word hBr hA (hBw _ m240) e3
  · -- the pass's 24 words
    obtain ⟨h8, h24⟩ := gpass_offW (c.gpAt s) inP stream x hx
    have hmem : (⟨0, 328 + 8 * (x.1 / 8), 8, .var (106 + x.1 / 8)⟩ : Write) ∈ passW :=
      List.mem_append_right _ (List.mem_map.mpr ⟨x.1 / 8, List.mem_range.mpr h24, rfl⟩)
    have h := at2_word hBr hA (hBw _ hmem) (x := g (106 + x.1 / 8)) rfl
    rw [hpw x hx, show 328 + 8 * (x.1 / 8) = 328 + x.1 by omega] at h
    rw [Call.fr_off]
    exact h
  · -- the stream byte
    have hi1 : i < 1 := hi
    obtain rfl : i = 0 := by omega
    have h : st.data.dmem.get? ((B.envAt k g st.data).base 0 + BitVec.ofNat 64 (520 + 0)) =
        some (NativeRustcX64.Sym.byteOf (g 131) 0) := hA.m.known ⟨0, 520, 1, .var 131⟩ (hBw _ m520) 0 (by decide)
    rw [b0, byte_flag hst] at h
    rw [Call.fr_off]
    show st.data.dmem.get? (c.fr 520 + BitVec.ofNat 64 0) = some (if stream then 1 else 0)
    rw [show c.fr 520 + BitVec.ofNat 64 0 = c.fr 520 from BitVec.add_zero _]
    exact h

/-- **The closure's invariant** at a cut past the dispatch's head, for the record between two passes. -/
theorem Call.wInv {B : Cut2} (hp : Pre c) (hin : c.InlShared it) (hps : c.PassShared it) (hBr : B.rs = gaRs)
    (hBw : ∀ w ∈ passW, w ∈ B.words) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g st (rtRel R))
    (hN : c.WGaN it s inP g st.data) (hL : c.LateP it σ ls st.data.dmem) :
    ∃ ev tb stream, NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧
      (stream = true → c.a.w.toNat % 64 = 0 ∧ c.a.numNtts % 8 = 0) ∧
      (c.wjob s inP ev tb stream).Inv st.data.dmem := by
  obtain ⟨stream, hal, henv⟩ := Call.WGaN.genv hp hin hBr hBw hA hN hL
  obtain ⟨ev, tb, hntt, htab, -, -⟩ := hp.inputs hin
  have rest : ∀ {x : BitVec 64 × Nat}, x ∈ nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables →
      ∀ i < x.2, st.data.dmem.get? (x.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (x.1 + BitVec.ofNat 64 i) :=
    fun {x} hx i hi => by
      have hq := ProverAsm.Runtime.inRange_ofLt (a := x.1) hi
      exact hL.same hp (hp.input_far hin hntt ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), hq⟩
        fun hw => hp.window_apart hntt hw (.inr (List.mem_cons_of_mem _ hx)) hq)
  have hsrc : SrcTableAt st.data.dmem := ⟨hps.table.1, fun i hi => by
    obtain ⟨v, hv, he⟩ := hps.table.2 i hi
    refine ⟨v, hv.of_agree fun j hj => ?_, he⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hL.same hp (hps.far (ProverAsm.Runtime.inRange_ofLt (by omega)))⟩
  refine ⟨ev, tb, stream, hntt, hal, ?_, hntt.agree fun r hr => ?_, fun t ht => ?_, ?_⟩
  · rw [Call.wjob_src]
    exact henv
  · exact rest (List.mem_append_left _ hr)
  · exact (htab t ht).agree (rest (x := (addrOf t.1, t.2.length))
      (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  · cases inP <;> exact hsrc

/-! ## The site at 619 -/

/-- **Directive 619 is a site of the pool's dispatch**, between two passes. -/
theorem Call.wPool_site (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hps : c.PassShared it) (ht : c.ScratchTls it) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.WPool it s inP) g st (rtRel R))
    (hL : c.LateP it σ ls st.data.dmem) : PoolSite (winSite s) c it ls σ st.data := by
  obtain ⟨hN, -, hT⟩ := hA.p
  obtain ⟨h17, -⟩ := fixed_vals hA
  have b0 : (c619.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (A := c619) (r := 0) (j := 17) (n := fsz + 8) rfl)).trans h17
  obtain ⟨r1, r2, r3⟩ := c619_regs
  have hsp : reg st.data .rsp = (c619.envAt k g st.data).base 0 + BitVec.ofInt 64 8 := hA.m.regs .rsp _ r1
  have h12 : reg st.data .r12 = g 83 := hA.m.regs .r12 _ r2
  have h13 : reg st.data .r13 = g 87 := hA.m.regs .r13 _ r3
  have hi : WordAt st.data.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat :=
    po_word (at2_word (B := c619) rfl hA c619_it (x := it) hN.addr)
  refine hL.poolSite (winSite_ok s) hp hsh hin hs hps hs.vt ht.windowVt hT ?_ hN.df ?_ hi ?_
  · show reg st.data .rsp = _
    rw [hsp, b0]
    rfl
  · show (reg st.data .r13).toNat = c.stepAt s
    rw [h13]
    exact hN.count
  · show (reg st.data .r12).toNat = c.gAt s
    rw [h12]
    exact hN.layers

end

end

#guard_axioms winSite_ok
#guard_axioms Call.wInv
#guard_axioms Call.wPool_site

end ProverX64V3Clmul.Ntt.Transform
