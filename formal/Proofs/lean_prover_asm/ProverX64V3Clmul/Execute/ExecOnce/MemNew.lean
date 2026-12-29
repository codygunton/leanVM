module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopFrees
public import ProverX64V3Clmul.Hints.Contract
import ProverX64V3Clmul.Execute.ExecOnce.Fmt0
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `GPow::new` into the frame (1026 to 1052)

`execute_once` builds `Mem`'s `g` in its own frame, 648 bytes at 808: the powers up to `max(main_frame,
prog.len() + 2)`.

- `win_frame`: a byte of a range of the frame; `win_safe`: it is no byte of the runtime's nor of a callee's stack, and
  no GOT slot's; `held_gift`: a call given such a range keeps the held bytes;
- `frame_call`: a call that fills a range of the frame and may hand out blocks or stop, between two cuts
  without a window;
- `HintRo`: `GPow::new`'s read-only constants, areas of the entry, in the memory facts;
- `upto_eval`: the bound the code computes; `c1026_step`: the call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier (Region LiveSwap)
open ProverX64V3Clmul.Shim (SpecOrAlloc)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt GPowNewAllocSpec GPowNewPre GPowNewPost gpowNewFrame gpowNewLabel
  lookupLabels)

@[expose] public section

/-- **`GPow::new`'s read-only constants**: each lookup's 16 bytes and `FROBENIUS`' tables, areas of the entry
whose bytes `M` gives, and the GOT slot of `__errno_location`, which `Once::call` loads, an area off `TABLE`.
Not proved on this base: it is a fact of the image. -/
structure HintRo [Kraken.Labels] (c : Call) (M : DataMem → Prop) : Prop where
  look : ∀ l ∈ lookupLabels, c.fr.Area (addrOf l) 16 ∧ (addrOf l).toNat % 16 = 0
  frob : c.fr.Area (addrOf ProverX64V3Clmul.Field.Inv.frobLabel) 6144
  errno : c.fr.Area (gotAddr "__errno_location") 8 ∧
    Apart (addrOf Hints.tableLabel) Hints.tableBytes (gotAddr "__errno_location") 8
  bytes : ∀ d, M d → (∀ l ∈ lookupLabels, BytesAt d (addrOf l) ProverX64V3Clmul.Field.Inv.spillBytes) ∧
    ProverX64V3Clmul.Field.Inv.FrobeniusAt d (addrOf ProverX64V3Clmul.Field.Inv.frobLabel)

/-- `max(main_frame, prog.len() + 2)`, as the code computes it. -/
def uptoS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.var 30) (.bin .add .W64 (.var 31) (.lit 2))))
    (.not (.cmp .eq .W64 (.var 30) (.bin .add .W64 (.var 31) (.lit 2))))) (.var 30) (.bin .add .W64 (.var 31) (.lit 2))

/-- **At 1052**: `GPow::new(u)` at `base + 808`, in the blocks `h`. -/
structure PGp [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop) (u : Nat)
    (h : GPowHdr) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 (h.blocks (ProverAsm.Model.Hints.GPow.new u) ++ bl) M g d where
  gp : GPowAt d.dmem (c.fr.base + BitVec.ofNat 64 808) h (ProverAsm.Model.Hints.GPow.new u)
  fresh : ∀ b ∈ h.blocks (ProverAsm.Model.Hints.GPow.new u), b ∉ bl
  disj : TranscriptTier.Disjoint (h.blocks (ProverAsm.Model.Hints.GPow.new u))

end

public section

section
variable [Kraken.Labels] {E : Env}

theorem upto_eval {mf nc : Nat} (h30 : E.vars 30 = BitVec.ofNat 64 mf) (h31 : E.vars 31 = BitVec.ofNat 64 nc)
    (hm : mf < 2 ^ 64) (hn : nc + 2 < 2 ^ 64) : (uptoS.eval E).toNat = max (nc + 2) mf := by
  have h2 : (Sym.bin .add .W64 (.var 31) (.lit 2)).eval E = BitVec.ofNat 64 (nc + 2) := add_eval h31 rfl
  have hle := leS_eval (E := E) (a := .var 30) (b := .bin .add .W64 (.var 31) (.lit 2)) h30 h2 hm hn
  have hc : (SBool.and (.not (.cmp .ult .W64 (.var 30) (.bin .add .W64 (.var 31) (.lit 2))))
      (.not (.cmp .eq .W64 (.var 30) (.bin .add .W64 (.var 31) (.lit 2))))).eval E = !decide (mf ≤ nc + 2) :=
    (Bool.not_or _ _).symm.trans (congrArg (!·) hle)
  have hi : uptoS.eval E = if (!decide (mf ≤ nc + 2)) = true then BitVec.ofNat 64 mf else BitVec.ofNat 64 (nc + 2) := by
    rw [← hc, ← h30, ← h2]
    rfl
  rw [hi]
  by_cases h : mf ≤ nc + 2
  · rw [decide_eq_true h, ite_eq_right (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    omega
  · rw [decide_eq_false h, ite_eq_left (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
    omega

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}

omit [Host] in
/-- A byte of `n` bytes of the frame from `o`. -/
theorem win_frame {b : BitVec 64} {o n : Nat} {a : BitVec 64} (h : InRange (b + BitVec.ofNat 64 o) n a) :
    ∃ j, o ≤ j ∧ j < o + n ∧ a = b + BitVec.ofNat 64 j := by
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr h
  exact ⟨o + i, by omega, by omega, addr_add _ _ _⟩

/-- **A range of the frame at a call** from the frame's base: data memory that does not wrap, none of it the runtime's,
of the callee's stack or of a GOT slot. -/
theorem win_safe (he : Entry c) {σ' : RtState} {d : MachineData} (hrt : c.fr.RtNow σ' bl d) (hd : rspOf d = c.fr.base)
    (hk : c.fr.Keeps d) {o n : Nat} (h8 : 8 ≤ o) (hn : 0 < n) (hon : o + n ≤ frameSize + 8) :
    NoWrap (c.fr.base + BitVec.ofNat 64 o) n ∧ Mapped d.dmem (c.fr.base + BitVec.ofNat 64 o) n ∧
      GotApart (c.fr.base + BitVec.ofNat 64 o) n ∧
      (∀ a, InRange (c.fr.base + BitVec.ofNat 64 o) n a → ¬ σ'.own a ∧ ¬ scratchRet d c.S a) := by
  have hc : c.fr.Clean (c.fr.base + BitVec.ofNat 64 o) n := he.ok.frame_clean.sub hon hn
  obtain ⟨hs1, -, hs4, hsb⟩ := stack_facts he
  have hF : frameSize = 2896 := rfl
  refine ⟨hc.1, hc.mapped hk, fun l hl i hi hin ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨j, -, hj, e⟩ := win_frame hin
    refine Apart.not_inRange (Apart.symm' (he.ok.frame_got hl)) (he.ok.2.2.2.2.1.1 l hl).2.1 he.ok.frame_clean.1 hi ?_
    rw [e]
    exact ProverX64V3Clmul.Hints.inRange_off0 (show j < frameSize + 8 by omega)
  · obtain ⟨j, hj1, hj2, rfl⟩ := win_frame ha
    refine ⟨Fr.not_own_clean hrt.own he.ok.frame_clean (show j < frameSize + 8 by omega), fun hs ↦ ?_⟩
    have hx := frame_off he (o := j) (by omega)
    unfold scratchRet at hs
    rw [hd, inRange_iff (by rw [hsb]; omega), hsb, hx] at hs
    omega

/-- **A call given a range of the frame** keeps the held bytes. -/
theorem held_gift (he : Entry c) {σ' σ'' : RtState} {d1 d2 : MachineData} (hrt : c.fr.RtNow σ' bl d1)
    (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1) {o n : Nat} (hon : o + n ≤ frameSize + 8)
    (hpost : RtPost c.rt c.S σ' σ'' (InRange (c.fr.base + BitVec.ofNat 64 o) n) d1 d2) {a : BitVec 64}
    (ha : Held c bl a) : d2.dmem.get? a = d1.dmem.get? a := by
  refine hpost.2.2.2.1 _ ?_
  rcases ha with ⟨X, hX, hin⟩ | ⟨b, m, hb, hin⟩
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    obtain ⟨hmap, -, hH⟩ := hrt.handed X hX
    rintro (h | h | h | h)
    · exact (hH i hi).2.1 h
    · exact he.ok.not_scratchRet_of_heapish (hrt.heapish hX i hi) (he.ok.scratch_sub hd (scratchRet_of_scratch' h))
    · obtain ⟨j, -, hj, e⟩ := win_frame h
      exact Fr.heapish_not_clean (hrt.heapish hX i hi) he.ok.frame_clean (show j < frameSize + 8 by omega) e
    · have := hmap i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    have hcl := he.ok.clean_of_area hb
    rintro (h | h | h | h)
    · exact Fr.not_own_clean hrt.own hcl hi h
    · exact hcl.2.2 i hi (he.ok.scratch_out hd h)
    · obtain ⟨j, -, hj, e⟩ := win_frame h
      refine Apart.not_inRange (Apart.symm' (he.ok.area_frame hb)) hcl.1 he.ok.frame_clean.1 hi ?_
      rw [e]
      exact ProverX64V3Clmul.Hints.inRange_off0 (show j < frameSize + 8 by omega)
    · have := hcl.mapped hk i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      exact absurd this (by decide)

omit [Host] in
/-- **A block that a call hands out** is none of the function's. -/
theorem handed_new [Kraken.Labels] {σ' σ'' : RtState} {d1 d2 : MachineData} (hrt : c.fr.RtNow σ' bl d1) {S : Nat}
    {b : Region} (h : Handed S σ' σ'' (fun _ ↦ False) d1 d2 b.1 b.2) (hpos : 0 < b.2) : b ∉ bl := fun hb ↦ by
  obtain ⟨hmap, -, hH⟩ := hrt.handed b hb
  rcases (h.2.2 0 hpos).1 with h | h | h
  · exact (hH 0 hpos).2.1 h
  · have := hmap 0 hpos
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact h

/-- **A leaf that calls a function which fills `n` bytes of the frame from `o`**, hands out the blocks `eb` and
may stop,
between two cuts without a window. `R` is what the call leaves beside the runtime. -/
theorem frame_call (he : Entry c) (hl : EoLabs c) {A B : Cut2} (hrsA : A.rs = rs2) (hrsB : B.rs = rs2)
    (hlb : A.labels = labels2) (hbA : A.bounds = frameAl)
    (hbB : B.bounds = frameAl) (haB : B.aliases = []) {S : SState} {o n : Nat} (hon : o + n ≤ frameSize + 8)
    (hok : callOk2 [] [] [] A B 12 S lim0 [(0, o, o + n)] [] = true)
    (hcov : (A.dirty ++ lim0 ++ [(0, o, o + n)]).all (covered [] (exOf [] []) A B) = true)
    (hr : S.reg .rsp = some (.ptr 0 0)) (hM : HeldM c bl M) (hA : AtD k c D A P g st) (hP : PAft c g0 bl M g st.data)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {R : List Region → MachineData → Prop}
    (hcall : ∀ σ', c.fr.RtNow σ' bl st1.data → rspOf st1.data = c.fr.base → c.fr.Keeps st1.data →
      st1.data.df = false → M st1.data.dmem → ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        SpecOrAlloc (Kraken.label! l) Pc Qc ∧ Pc st1.data ∧ ∀ d2, Qc st1.data d2 → d2.df = false ∧ ∃ σ'' eb,
          RtPost c.rt c.S σ' σ'' (InRange (c.fr.base + BitVec.ofNat 64 o) n) st1.data d2 ∧
          (∀ q, InRange (c.fr.base + BitVec.ofNat 64 o) n q → ¬ σ''.own q) ∧ LiveSwap σ' σ'' [] eb ∧
          (∀ b ∈ eb, Handed c.S σ' σ'' (fun _ ↦ False) st1.data d2 b.1 b.2) ∧ HoleKept st1.data d2 ∧ R eb d2) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g' eb, (∀ j, g' j = g j) ∧
      AtD k c D B (fun g d ↦ PAft c g0 (eb ++ bl) M g d ∧ (∀ b ∈ eb, b ∉ bl) ∧ R eb d) g' st') st1 := by
  have hrs : A.rs = baseRs ++ [(52, 32), (156, 16)] := hrsA
  have hW := callOk2_within hok
  obtain ⟨σ', hrt⟩ := hP.rt
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have hreg0 : (A.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8) := region0 hrs hA
  have hb0 : (A.envAt k g st.data).base 0 = c.fr.base := Env.base_eq hreg0
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hr]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrt1 : c.fr.RtNow σ' bl st1.data := rtNow_leaf hA hrt hm hW (frame_writes he hrs hA hrt)
  have hmem1 : M st1.data.dmem := hM _ _ (fun _ hh ↦ held_leaf he hrs hA hm hW hrt hh) hP.mem
  obtain ⟨Pc, Qc, hspec, hPc, hpost⟩ := hcall σ' hrt1 hrsp1 hkm (hm.df.trans hP.df) hmem1
  have hgk : ∀ d2 j, gC [] [] [] (A.envAt k g st.data) d2 j = g j := fun d2 j ↦
    gC_gok [] [] [] (A.envAt k g st.data) d2 j rfl
  -- the blocks handed out are the return's
  refine (At2.callS (Stp := AtAllocFailure) (B := B) (P' := fun g d ↦ ∃ eb, PAft c g0 (eb ++ bl) M g d ∧
      (∀ b ∈ eb, b ∉ bl) ∧ R eb d)
    (H' := fun g a ↦ heap c g a ∨ D a) hA hm hpc hspec hPc rfl (σ := []) (res := []) (resM := []) (p := 12)
    (lim := lim0)
    (clim := [(0, o, o + n)]) (cp := []) (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False) hok fun st2 hq ↦ ?_).mono
      fun st2 h ↦ ?_
  · obtain ⟨hdf2, σ'', eb, h1, h2, h3, h4, h5, h6⟩ := hpost _ hq
    have hce := Fr.callEff_gift he.ok hrt1 hrsp1 hkm h1 (E := A.envAt k g st.data) (B := B)
      (g' := gC [] [] [] (A.envAt k g st.data) st2.data) (p := 12) (clim := [(0, o, o + n)])
      (fun a ha ↦ by
        obtain ⟨j, hj1, hj2, rfl⟩ := win_frame ha
        have hx := frame_off he (o := j) (by omega)
        exact ⟨(0, o, o + n), List.mem_singleton_self _, c.fr.base, frameSize + 8, hreg0,
          by dsimp only; omega, by dsimp only; omega⟩)
      (fun r b n hr i hi ↦ (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi ↦ ⟨Fr.not_own_clean hrt1.own (rs2_clean he hl hrsA hlb hA hr) hi,
        fun h ↦ (rs2_clean he hl hrsA hlb hA hr).2.2 i hi (he.ok.scratch_out hrsp1 h)⟩)
    refine ⟨hce, fun x hx ↦ (by cases hx), fresh2_none (B := B) (p := 12) (by rw [hrsB]; decide),
      fun q hq ↦ (by rw [haB] at hq; cases hq), fun q hq ↦ ?_, fun a ha ↦ ?_, eb, ?_,
      fun b hb ↦ handed_new hrt1 (h4 b hb) ((h1.2.2.1.2.2 b ((h3 b).2 (.inr hb))).2.2.2.2.1), h6⟩
    · exact frameAl_carry (A := A) (B := B) (g := g) (d := st.data) (mA := []) (mB := [])
        (hrsA.trans (List.append_nil _).symm) (hrsB.trans (List.append_nil _).symm) (hgk _ 17) (hgk _ 156)
        (fun q hq ↦ hA.m.bounds q.1 q.2 (show q ∈ A.bounds by rw [hbA]; exact hq)) q (by rw [hbB] at hq; exact hq)
    · exact ha.elim (fun h ↦ .inl (covered_all (gC_gok [] [] [] _ st2.data) hcov h)) fun h ↦ .inr (.inl h)
    · exact
        { df := hdf2
          ghosts := fun j hj ↦ (hgk _ j).trans (hP.ghosts j hj)
          rt := ⟨σ'', RtNow.fresh he.ok hrt1 hkm h1 h2 h3 h4 h5⟩
          mem := hM _ _ (fun _ ha ↦ held_gift he hrt1 hrsp1 hkm hon h1 ha) hmem1 }
  · rcases h with h | h
    · obtain ⟨eb, h1, h2⟩ := h.p
      exact .inr ⟨_, eb, hgk _, { h with p := ⟨h1, h2⟩ }⟩
    · exact .inl h

/-- **1026's step**: `GPow::new` returns with `g` at 808 (1052), or an allocation fails. `Sg` is the stack of its
  callees. -/
theorem c1026_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) {Sg : Nat} (hS : Sg + gpowNewFrame = c.S)
    (hnew : GPowNewAllocSpec c.rt Sg) (hM : HeldM c bl M) (hro : HintRo c M) {mf nc : Nat}
    (h30 : g 30 = BitVec.ofNat 64 mf) (h31 : g 31 = BitVec.ofNat 64 nc) (hmf : mf < 2 ^ 64) (hnc : nc + 2 < 2 ^ 64)
    (hu : max (nc + 2) mf < ProverAsm.Model.Hints.maxIndex)
    (hA : AtD k c D c1026 (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ ∃ g' h, (∀ j, g' j = g j) ∧
      AtD k c D c1052 (PGp c g0 bl M (max (nc + 2) mf) h) g' st') st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  obtain ⟨hok, hcov⟩ := ok_c1026F
  obtain ⟨rsp, rdi, rsi⟩ := call_c1026_0
  have hrs : c1026.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  refine At2.walk hp hA wk1026 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hdi : reg st1.data .rdi = c.fr.base + BitVec.ofNat 64 808 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    show (c1026.envAt k g st.data).base 0 + BitVec.ofInt 64 808 = _
    rw [Env.base_eq (region0 hrs hA), show BitVec.ofInt 64 808 = BitVec.ofNat 64 808 from rfl]
  have hsi : (reg st1.data .rsi).toNat = max (nc + 2) mf := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi]
    exact upto_eval (E := c1026.envAt k g st.data) h30 h31 hmf hnc
  refine (frame_call he hl (A := c1026) (B := c1052) (o := 808) (n := 648) rfl rfl rfl rfl rfl rfl (by decide)
    hok hcov rsp hM hA hP hm hpc (R := fun eb d2 ↦ ∃ h : GPowHdr, eb = h.blocks (ProverAsm.Model.Hints.GPow.new
      (max (nc + 2) mf)) ∧ TranscriptTier.Disjoint (h.blocks (ProverAsm.Model.Hints.GPow.new (max (nc + 2) mf))) ∧
      GPowAt d2.dmem (c.fr.base + BitVec.ofNat 64 808) h (ProverAsm.Model.Hints.GPow.new (max (nc + 2) mf)))
    fun σ' hrt1 hrsp1 hkm hdf1 hmem1 ↦ ⟨_, _, (hnew σ').orAlloc, ?_, fun d2 hq ↦ ?_⟩).mono fun st' h ↦ ?_
  · -- the precondition
    obtain ⟨w1, w2, w3, w4⟩ := win_safe he hrt1 hrsp1 hkm (o := 808) (n := 648) (by decide) (by decide) (by decide)
    obtain ⟨hs1, hs2, hs4, hsb⟩ := stack_facts he
    have hF : frameSize = 2896 := rfl
    have halign : (rspOf st1.data).toNat % 16 = 8 := by
      have ha := he.align
      rw [hrsp1, hs4]
      omega
    have h808 := frame_off he (o := 808) (by decide)
    -- an area of the entry, as the callee reads it
    have area : ∀ {a : BitVec 64} {n : Nat}, 0 < n → c.fr.Area a n →
        ProverX64V3Clmul.Hints.ConstArea σ' st1.data c.S a n ∧ Apart a n (c.fr.base + BitVec.ofNat 64 808) 648 :=
      fun {a n} h0 ha ↦ by
        have hcl := he.ok.clean_of_area ha
        have hfr : Apart a n c.fr.base (frameSize + 8) := Apart.symm' (he.ok.area_frame ha)
        have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
        have hrd := (readOk_area he hrsp1 hkm ha (Nat.le_refl _)).2.2
        refine ⟨⟨hcl.1, ?_, fun i hi ↦ Fr.not_own_clean hrt1.own hcl hi⟩, ?_⟩
        · by_contra hna
          have hnw := hcl.1
          unfold Apart at hna
          unfold NoWrap at hnw
          rw [hrsp1, hsb] at hna
          -- a common byte
          have key : ∃ i < n, scratchRet st1.data c.S (a + BitVec.ofNat 64 i) := by
            refine ⟨c.fr.base.toNat - c.S - a.toNat, by omega, ?_⟩
            unfold scratchRet
            rw [hrsp1, inRange_iff (by rw [hsb]; omega), hsb, toNat_add_ofNat _ _ (by omega)]
            omega
          obtain ⟨i, hi, hs⟩ := key
          exact (hrd i hi).2.1 hs
        · unfold Apart NoWrap at *
          rw [h808]
          omega
    have slot := And.intro (readOk_area he hrsp1 hkm hro.errno.1 (Nat.le_refl _)).1 (area (by decide) hro.errno.1).1
    refine ⟨?_, hsi ▸ hu⟩
    unfold GPowNewPre
    rw [hS, hdi]
    refine ⟨he.ok.rtPre_call hrt1 hrsp1 hkm, hdf1, halign, ⟨fun l hl' ↦ ⟨(hro.bytes _ hmem1).1 l hl', (hro.look
      l hl').2,
      (area (by decide) (hro.look l hl').1).1⟩, ⟨(hro.bytes _ hmem1).2, slot, hro.errno.2⟩,
      (area (by decide) hro.frob).1⟩,
      ⟨fun b hb ↦ (by cases hb), w2, ⟨fun b hb ↦ ?_, ?_⟩, ?_, w3⟩, fun b hb ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · show NoWrap (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8)
        unfold NoWrap
        rw [hrsp1, hsb]
        omega
      · exact w1
    · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.mp hb
      show Apart (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8) (c.fr.base + BitVec.ofNat 64 808) 648
      unfold Apart
      rw [hrsp1, hsb, h808]
      omega
    · rintro q ⟨x, hx, hq⟩
      obtain rfl := List.mem_singleton.mp hx
      exact (w4 q hq).1
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨fun l hl' ↦ (area (by decide) (hro.look l hl').1).2, (area (by decide) hro.frob).2,
        (area (by decide) hro.errno.1).2⟩
  · -- the return
    unfold GPowNewPost at hq
    rw [hS, hdi, hsi] at hq
    obtain ⟨hdf2, σ'', h, h1, h2, h3, h4, h5, h7, h6⟩ := hq
    exact ⟨hdf2, σ'', _, h1, fun q hq ↦ h2 q ⟨_, List.mem_singleton_self _, hq⟩, h4, h5, h6, h, rfl, h7, h3⟩
  · rcases h with h | ⟨g', eb, hg, hB⟩
    · exact .inl h
    · obtain ⟨hB1, hfr, h, rfl, hdj, hgp⟩ := hB.p
      exact .inr ⟨g', h, hg, { hB with p := { toPAft := hB1, gp := hgp, fresh := hfr, disj := hdj } }⟩

#guard_axioms frame_call
#guard_axioms c1026_step

end

end ProverX64V3Clmul.Execute.ExecOnce
