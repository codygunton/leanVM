module

public import ProverX64V3Clmul.Ntt.Transform.TpInline
public import ProverX64V3Clmul.Ntt.Transform.TpAfter
public import ProverX64V3Clmul.Ntt.Transpose.JobCut
import ProverAsm.Heavy

/-!
# `transform`: after the transpose's inline call, the machine is at the cut `c425`

`Call.InlinedT.at425`: the closure's return (`Call.InlinedT`) is the cut `c425`, so `Call.s425` runs on.
`Call.InlT.to438` joins the call and that run: from 424 to the gathered passes' call (438) or past the passes (820).

The cut's regions (`Call.regs`: the frame with the stack argument, the window's record, the table's header, the source,
the result and `TOPOLOGY`, and the `IN_TASK` byte) are off all that the closure changes or releases (`Pre.regs_free`).

**The premise** `Call.CallerOff` is what `TransformPre` does not say of two places of the caller: the stack argument's
word is apart from the window and in no worker's scratch; `IN_TASK`'s byte is off the call's stack and in no worker's
scratch. `Call.Entry.of_pre` (`WholePre.lean`) gives it from `TransformPreOnce`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (tlmStack ghostVal cut_byte env_byte)

set_option Elab.async false

@[expose] public section

/-- **What the run after a transpose needs of the caller's memory**; `it` is `IN_TASK`'s byte. -/
structure Call.CallerOff [Kraken.Labels] (c : Call) (it : BitVec 64) : Prop where
  argWindow : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q
  argScr : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ InRegions (c.sc.regions c.T) q
  itStack : ¬ scratchRet c.m0 c.S it
  itScr : ¬ InRegions (c.sc.regions c.T) it

end

public section

/-! ## The checks -/

/-- **The cuts of the two paths before the transpose runs**: `c305` and `c424`, which differ in the directive, the
registers and the return address. -/
@[expose] def tpCut (i r : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  { tpBase i regs [⟨7, 0, 1, .lit 1⟩] with ret := r }

/-- The registers of `c424` but RSP. -/
@[expose] def regs424 : List (Reg64 × Sym) := [(.rdi, .ptr 0 176), (.rsi, .lit 0), (.rdx, .var 31)] ++ regsT

theorem c424_cut : c424 = tpCut 424 425 regs424 := rfl

theorem c305_cut : c305 = tpCut 305 c305.ret regsT := rfl

/-- The words that `c425` knows are words of these cuts: ghosts, in the regions, and off the words of the frame that the
two paths write. -/
theorem c425_words : (c425.words.all fun w => (tpCut 0 0 []).words.contains w &&
    decide (w.r ≠ 0 ∨ 20 ≤ w.off ∧ (w.off + w.n ≤ 104 ∨ 112 ≤ w.off)) &&
    decide (w.off + w.n ≤ sizeAt (tpCut 0 0 []).toCut w.r) && ghostVal w.v) = true := by
  decide +kernel

theorem c425_labels : c425.labels = [(topologyLabel, 5)] := by
  decide +kernel

theorem c424_kept : c424.S.reg .rbx = some itS ∧ c424.S.reg .rbp = some (.var 25) ∧
    c424.S.reg .r12 = some (.var 2) := by
  decide +kernel

/-- **A value of ghosts** in two environments with the same ghosts and the same regions. -/
theorem ghostVal_same [Kraken.Labels] {E E' : Env} (hv : E.vars = E'.vars) (hr : E.regions = E'.regions) :
    ∀ {s : Sym}, ghostVal s = true → s.eval E = s.eval E'
  | .lit _, _ | .label _, _ => rfl
  | .var j, _ => congrFun hv j
  | .ptr r o, _ => by
    show E.base r + BitVec.ofInt 64 o = E'.base r + BitVec.ofInt 64 o
    unfold Env.base
    rw [hr]
  | .bin op w a b, h => by
    simp only [ghostVal, Bool.and_eq_true] at h
    show op.apply w _ _ = op.apply w _ _
    rw [ghostVal_same hv hr h.1, ghostVal_same hv hr h.2]
  | .reg _, h | .load .., h | .loadx .., h | .retAddr, h | .vreg _ _, h | .un .., h | .tern .., h | .ite .., h => by
    simp [ghostVal] at h

section
variable [Host] {k : Nat} {c : Call} {Sc S' : Nat} {it : BitVec 64}

/-! ## The cut's regions -/

/-- **A byte of the cut's regions**, the `IN_TASK` byte too, is off the window and in no worker's scratch, and is data
memory at the entry. -/
theorem Pre.regs_free (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hc : c.CallerOff it) {q : BitVec 64} (hq : InRegions c.regs q ∨ q = it) :
    ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      (c.m0.dmem.get? q).isSome := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, -, hmap8, -⟩ := hp.args
  obtain ⟨hfacts, -⟩ := hp.entry_facts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, hntt, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, hSA, -⟩ := hp.pre
  have hl : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables =
      (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) :: (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ::
        (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) :: (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++
          tableRegions transformTables)) := by
    simp only [TransformArgs.regions, List.cons_append, List.nil_append]
  have nw : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables, NoWrap r.1 r.2 :=
    fun _ h => (hR.entry h).1.1
  rw [hl] at nw
  obtain ⟨pb, p2⟩ := window_split hR
  have mw : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) ::
      (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) :: (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) ::
        (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables)) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  -- a byte of an argument's region
  have arg : ∀ r, r ∈ (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) ::
      (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) :: (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) ::
        (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables)) →
      (Apart r.1 r.2 c.a.w (8 * (c.a.windowRows * c.a.numNtts)) ∨
        Apart c.a.w (8 * (c.a.windowRows * c.a.numNtts)) r.1 r.2) → InRange r.1 r.2 q →
      ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∧ ¬ InRegions (c.sc.regions c.T) q := fun r hr ha hx =>
    ⟨fun hw => ha.elim (fun ha => Fragment.not_apart (nw r hr) (nw _ mw) hx hw ha)
      fun ha => Fragment.not_apart (nw _ mw) (nw r hr) hw hx ha,
      fun hx' => hSP q hx' ⟨r, by rw [hl]; exact hr, hx⟩⟩
  rcases hq with ⟨r, hr, hx⟩ | rfl
  · simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · -- the frame, the return address and the stack argument
      by_cases ha : InRange (off (rspOf c.m0) 8) 8 q
      · exact ⟨hc.argWindow q ha, hc.argScr q ha, BarFix.mapped hmap8 ha⟩
      · obtain ⟨g1, g2, g3, g4⟩ := hp.geo
        have hfr : InRange c.fbase 632 q := by
          have hx : (q - c.fbase).toNat < 640 := hx
          have ha : ¬ (q - (rspOf c.m0 + BitVec.ofNat 64 8)).toNat < 8 := ha
          show (q - c.fbase).toNat < 632
          rw [BitVec.toNat_sub, g4] at hx ⊢
          rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
          have := q.isLt
          have := (rspOf c.m0).isLt
          omega
        have hst := hp.fr_stk hfr
        refine ⟨fun hw => ?_, fun hx' => hs.scr q hx' hst, hp.stk_some hst⟩
        exact (region_off hp hR (by rw [hl]; exact mw) hw).1 hst
    · have hx : InRange c.a.win windowBytes q := by
        rw [← hrdx]
        exact Nat.lt_of_lt_of_le hx (by decide : 33 ≤ windowBytes)
      obtain ⟨h1, h2⟩ := arg _ (List.mem_cons_of_mem _ List.mem_cons_self)
        (.inl (pb (c.a.win, windowBytes) (List.mem_cons_of_mem _ List.mem_cons_self))) hx
      exact ⟨h1, h2, BarFix.mapped hin.win hx⟩
    · obtain ⟨h1, h2⟩ := arg (reg c.m0 .rsi, nttBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (by simp [nttRegions]))))))) (.inr (p2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (by simp [nttRegions])))))) hx
      exact ⟨h1, h2, BarFix.mapped (hfacts (reg c.m0 .rsi, 48) (by simp)).2 hx⟩
    · have hm := BarFix.mapped (hfacts (reg c.m0 .r8, 32) (by simp)).2 hx
      rw [hr8] at hx
      obtain ⟨h1, h2⟩ := arg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))) (.inr (p2 _ List.mem_cons_self)) hx
      exact ⟨h1, h2, hm⟩
    · obtain ⟨h1, h2⟩ := arg _ List.mem_cons_self (.inl (pb (reg c.m0 .rdi, 48) List.mem_cons_self)) hx
      exact ⟨h1, h2, BarFix.mapped (hfacts (reg c.m0 .rdi, 48) (by simp)).2 hx⟩
    · -- `TOPOLOGY`: a dispatch reads it
      obtain ⟨-, -, -, hn⟩ := hSA.2.2.2.1 q (.inl (.inr (.inl hx)))
      exact ⟨fun hw => hn ⟨_, List.mem_append_right _ (by rw [hl]; exact mw), hw⟩,
        fun ⟨r, hr, hx'⟩ => hn ⟨r, List.mem_append_left _ hr, hx'⟩,
        BarFix.mapped (hfacts (addrOf topologyLabel, 20) (by simp)).2 hx⟩
  · exact ⟨fun hw => hin.far ev tb hntt q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hw⟩ rfl, hc.itScr, hit.2.2.1⟩

/-- **No byte of the cut's regions is released.** -/
theorem Pre.regs_gone (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hc : c.CallerOff it) {q : BitVec 64} (ho : ¬ c.σ.own q) (hq : InRegions c.regs q ∨ q = it) : ¬ c.RtGone q := by
  obtain ⟨-, f2, f3⟩ := hp.regs_free hit hin hs hc hq
  rintro (hx | hx | ⟨i, hi, hx⟩)
  · exact ho hx
  · exact ProverAsm.Runtime.not_none_of_some f3 hx
  · exact f2 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩

/-! ## The cut -/

/-- **A byte that no path writes** is in the frame off the site's words, or off the frame. -/
theorem tp_word_off (hp : Pre c) {o : Nat} (h : 20 ≤ o ∧ (o < 104 ∨ 112 ≤ o) ∧ o < 632) :
    ¬ tileSite.InWr c.fbase (c.fbase + BitVec.ofNat 64 o) := by
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  rintro ⟨w, hw, hq⟩
  have hw : w ∈ [((0 : Nat), (20 : Nat)), (104, 8)] := hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · have hq : InRange (c.fbase + BitVec.ofNat 64 0) 20 (c.fbase + BitVec.ofNat 64 o) := hq
    rw [po_in (by decide) (by omega), po_add (by omega)] at hq
    omega
  · have hq : InRange (c.fbase + BitVec.ofNat 64 104) 8 (c.fbase + BitVec.ofNat 64 o) := hq
    rw [po_in (by decide) (by omega), po_add (by omega)] at hq
    omega

/-- **The machine at 425 is at `c425`**, `s` the state at the path's cut (305 or 424): the cut's registers, no byte of
the regions released, and none written but the site's words of the frame. -/
theorem Call.at425_of (hp : Pre c) {i r : Nat} {regs : List (Reg64 × Sym)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) (tpCut i r regs) P g s (rtRel c.σ.own)) (hT : c.TpAt Sc it g s.data)
    (hpc : st.pc = Host.addrOf (k + 425)) (hsp : rspOf st.data = c.fbase + 8#64) (hbx : reg st.data .rbx = it)
    (hbp : reg st.data .rbp = g 25) (h12 : reg st.data .r12 = g 2) (hdf : st.data.df = false)
    (hkept : KeptOff c.RtGone s.data.dmem st.data.dmem)
    (gone : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.RtGone q)
    (same : ∀ q, InRegions c.regs q ∨ q = it → ¬ tileSite.InWr c.fbase q →
      st.data.dmem.get? q = s.data.dmem.get? q) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c425 (c.TiledAt it) g st (rtRel c.RtGone) := by
  have h17 : g 17 = c.fbase := by
    show g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  -- a byte of one of the cut's regions
  have byte : ∀ (r' : Nat) (b : BitVec 64) (n : Nat), ((tpCut i r regs).regions g)[r']? = some (b, n) → ∀ j < n,
      InRegions c.regs (b + BitVec.ofNat 64 j) ∨ b + BitVec.ofNat 64 j = it := fun r' b n hb j hj => by
    by_cases hr : r' ∈ (tpCut i r regs).born
    · have hr : r' ∈ [7] := hr
      obtain rfl := List.mem_singleton.mp hr
      have h7 : ((tpCut i r regs).regions g)[7]? = some (g 81, 1) := rfl
      have hb1 : (g 81, 1) = (b, n) := Option.some.inj (h7.symm.trans hb)
      cases hb1
      obtain rfl : j = 0 := by omega
      exact .inr ((BitVec.add_zero _).trans hT.mem.addr)
    · exact .inl (Classical.not_not.mp (hA.outer r' b n hb hr j hj))
  have h0 : ((tpCut i r regs).regions g)[0]? = some (g 17, fsz + 8) := rfl
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hwf : (c425.envAt k g st.data).WFRo := by
    refine ⟨hA.wf.noWrap, fun r' b n hb j hj => ?_, hA.wf.disjointOf⟩
    exact hkept _ (gone _ (byte r' b n hb j hj)) (hA.wf.mapped r' b n hb j hj)
  refine ⟨hpc, hA.fixed, hwf, ?_, ?_, fun a hn => ?_, hA.outer, hA.born,
    ⟨hdf, hT.plan, hT.mem.addr, hT.mem.stk, hT.tls⟩⟩
  · -- the registers, the words and the aliases
    refine Cut2.match_of (fun p hr => ?_) (fun w hw j hj => ?_) (fun p hl => ?_)
      (tp_alias (B := c425) rfl rfl hT.mem.stk hT.tls) (fun p hv => absurd hv List.not_mem_nil)
      fun p hb => absurd hb List.not_mem_nil
    · have hr : p ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbx, itS), (.rbp, .var 25), (.r12, .var 2)] := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · have b0 : (c425.envAt k g st.data).base 0 = g 17 :=
          Env.base_eq (regions_at (A := c425) (r := 0) (j := 17) (n := fsz + 8) rfl)
        show rspOf st.data = (c425.envAt k g st.data).base 0 + BitVec.ofInt 64 8
        rw [b0, h17]
        exact hsp
      · show reg st.data .rbx = BinOp.apply .add .W64 (g 30) (addrOf inTaskDtpoffLabel)
        rw [hbx, po_sum]
        exact (hT.tls.trans hT.mem.addr).symm
      · exact hbp
      · exact h12
    · have hx := List.all_eq_true.mp c425_words w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hx
      obtain ⟨⟨⟨hmem, hoff⟩, hsz⟩, hgv⟩ := hx
      have hsz : w.off + w.n ≤ sizeAt (tpCut i r regs).toCut w.r := hsz
      obtain ⟨b, N, hb, hlt⟩ := cut_byte (C := (tpCut i r regs).toCut) (g := g) hsz hj
      have old := hA.m.known w hmem j hj
      rw [env_byte (C := tpCut i r regs) (d := s.data) hb] at old
      have h8 : ¬ tileSite.InWr c.fbase (b + BitVec.ofNat 64 (w.off + j)) := fun hx => by
        by_cases hr : w.r = 0
        · rw [hr] at hb
          have hb1 : (g 17, fsz + 8) = (b, N) := Option.some.inj (h0.symm.trans hb)
          cases hb1
          have hf : fsz + 8 = 632 := rfl
          rw [h17] at hx
          exact tp_word_off hp (by omega) hx
        · have hnw0 : NoWrap (g 17) (fsz + 8) := hA.wf.noWrap 0 _ _ h0
          have hap : Apart (g 17) (fsz + 8) b N :=
            hA.wf.disjointOf 0 w.r (g 17) b (fsz + 8) N (show (0 : Nat) ∉ [1, 2, 5, 6] by decide) (Ne.symm hr) h0 hb
          refine Fragment.not_apart hnw0 (hA.wf.noWrap w.r b N hb) ?_ (ProverAsm.Runtime.inRange_ofLt hlt) hap
          rw [h17]
          exact tileSite_ok.inWr hx
      refine (congrArg (fun a => st.data.dmem.get? a) (env_byte (C := c425) (d := st.data) hb)).trans
        ((same _ (byte w.r b N hb _ hlt) h8).trans (old.trans ?_))
      exact congrArg (fun v => some (NativeRustcX64.Sym.byteOf v j))
        (ghostVal_same (E := (tpCut i r regs).envAt k g s.data) (E' := c425.envAt k g st.data) rfl rfl hgv)
    · rw [c425_labels] at hl
      obtain rfl := List.mem_singleton.mp hl
      exact hA.m.labels topologyLabel 5 rfl
  · -- the data memory of the entry
    have hk : KeptRel (rtRel c.RtGone) c.m0.dmem s.data.dmem := hA.kept.mono_rt fun a ha => .inl ha
    exact KeptOff.rel fun p hg hm => hkept p hg (hk.getRt hg hm)
  · -- memory off the frame, the source's tag and the byte
    have hreg : InRegions c.regs a := Classical.not_not.mp fun ho => hn (.inr (.inr (.inl ho)))
    refine (same a (.inl hreg) fun h8 => hn (.inl ?_)).trans (hA.frame a fun hx => hn hx)
    have hlt : c.fbase.toNat ≤ a.toNat ∧ a.toNat < c.fbase.toNat + 624 := by
      obtain ⟨w, hw, hq⟩ := h8
      have hw : w ∈ [((0 : Nat), (20 : Nat)), (104, 8)] := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have hq : InRange (c.fbase + BitVec.ofNat 64 0) 20 a := hq
        rw [po_in (by decide) (by omega)] at hq
        omega
      · have hq : InRange (c.fbase + BitVec.ofNat 64 104) 8 a := hq
        rw [po_in (by decide) (by omega)] at hq
        omega
    refine ⟨(0, 0, 624), List.mem_cons_self, g 17, fsz + 8, h0, ?_, ?_⟩
    · rw [h17]
      exact hlt.1
    · rw [h17]
      exact hlt.2

/-- **After the inline call the machine is at `c425`**, `s` the state at 424. -/
theorem Call.InlinedT.at425 {σ : RtState} {s st : MachineState} (h : c.InlinedT k S' σ s.data st) (hp : Pre c)
    (hit : c.ItOk it) (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q)
    (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it) (hS : tlmStack S' + 624 ≤ c.S)
    {g : Nat → BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c425 (c.TiledAt it) g st (rtRel c.RtGone) := by
  have hT := hA.p.1
  have hrl := hT.plan.noLanes
  have hT0 : 0 < c.T := by
    obtain ⟨_, _, -, -, -, -, hT⟩ := hp.topo
    exact hT
  obtain ⟨e, hsp, -⟩ := h.call
  -- the runtime's bytes and the stack below the frame
  have off1 : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.σ.own q ∧
      ¬ InRange (c.fbase - BitVec.ofNat 64 (tlmStack S')) (tlmStack S') q := by
    rintro q (hq | rfl)
    · exact hp.regs_off harg hS hq
    · refine ⟨hit.2.1, fun hx => hc.itStack (hp.callee_stk hS hsp (BarFix.toRet ?_)).1⟩
      show InRange (rspOf e - BitVec.ofNat 64 (tlmStack S')) (tlmStack S') q
      rw [hsp]
      exact hx
  obtain ⟨r1, r2, r3⟩ := c424_kept
  have hA' : At2 k c.m0 fsz c.Out (fun _ _ => False) (tpCut 424 425 regs424) (c.InlT Sc it) g s (rtRel c.σ.own) := by
    rw [← c424_cut]
    exact hA
  refine Call.at425_of hp hA' hT h.pc h.rsp ?_
    ((h.saved .rbp (by simp [Open.callee])).trans (hA.m.regs .rbp _ r2))
    ((h.saved .r12 (by simp [Open.callee])).trans (hA.m.regs .r12 _ r3)) h.df h.kept
    (fun q hq => hp.regs_gone hit hin hs hc (off1 q hq).1 hq) fun q hq h8 => h.same q fun hx => ?_
  · have hbx : reg s.data .rbx = BinOp.apply .add .W64 (g 30) (addrOf inTaskDtpoffLabel) := hA.m.regs .rbx _ r1
    rw [po_sum] at hbx
    exact (h.saved .rbx (by simp [Open.callee])).trans (hbx.trans (hT.tls.trans hT.mem.addr))
  · obtain ⟨f1, f2, f3⟩ := hp.regs_free hit hin hs hc hq
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact h8 (tileSite_ok.slotWr hx)
    · exact f1 (Nat.lt_of_lt_of_le hx (Call.tcap_out_le hp hrl))
    · exact (off1 q hq).2 hx
    · rcases hx with hx | hx
      · exact f2 ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hT0, List.mem_cons_self⟩, hx⟩
      · exact f2 ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hT0, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
    · exact (off1 q hq).1 hx
    · exact ProverAsm.Runtime.not_none_of_some f3 hx

/-- **`transform`'s transpose on the inline path, to the gathered passes' call**: from 424 through the closure's call
(`Call.InlinedT`, at `st`) to 438, before the call of `__tls_get_addr@PLT` runs, or past the passes (820). -/
theorem Call.InlT.to438 {Stp : MachineState → Prop} {kt most : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hcal : ProverX64V3Clmul.Ntt.Transpose.TlmCalleesTo Stp c.rt S' (c.sc.tbs 0) most)
    (hmost : c.tcap.chunk < 2 ^ 64 → (c.tcap.chunk + 7) / 8 ≤ most) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it) (hc : c.CallerOff it)
    (hS : tlmStack S' + 624 ≤ c.S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun s' => Stp s' ∨ ∃ σ st, c.InlinedT k S' σ s.data st ∧
      ((c.a.start < planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧ c.LandsR k c.RtGone c438t (c.TiledAt it) s') ∨
        (planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start ∧ c.LandsR k c.RtGone c820t (c.TiledAt it) s')) ∧
      Kept st.data.dmem s'.data.dmem ∧ SameOutside st.data.dmem s'.data.dmem (c.WD it)) s := by
  refine (Call.InlT.transposed hk hkt hcal hmost hp hit hSc hsh hs hin ht hS hA).bind fun st h => ?_
  rcases h with h | ⟨σ, h⟩
  · exact .done _ (.inl h)
  · exact (Call.s425 hp hk ⟨g, h.at425 hp hit harg hs hin hc hS hA⟩).mono fun s' h' => .inr ⟨σ, st, h, h'⟩

end

end

#guard_axioms Pre.regs_free
#guard_axioms Call.InlinedT.at425
#guard_axioms Call.InlT.to438

end ProverX64V3Clmul.Ntt.Transform
