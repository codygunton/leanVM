module

public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Steps
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddSlotState
public import ProverX64V3Clmul.Trace.Common
public import ProverAsm.Runtime.X64.PoolInit.Kit
public import ProverAsm.Commit.X64.Keep.CommitNamed
import ProverAsm.Heavy

/-!
# `bind` meets its contract

`poly_step` (`30` to `166` or `181`): the round's polynomial at the challenge, in the value (`poly_run`); `ret_run` (`166` to the return): the
challenge pushed to the point, the registers popped. `bind_run` puts the parts together for any stops of the callees, and
**`bind_correct`** is `BindCorrect`: the placed code meets `BindSpec`, given its callees' contracts.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Commit.Room (SpecVia)
open ProverX64V3Clmul.KeccakGkr.ProverBind (code)
open ProverX64V3Clmul.Runtime (wroteAt_get GrowFits AllocAbort GrowOneAbortFor)
open ProverX64V3Clmul.Field.Powers (F192At spillBytes gSpillLo gSpillHi)
open ProverAsm.Runtime.X64.GrowOneCopies (f192GrowOneSym)

set_option Elab.async false

public section

/-! ## Elements as bytes -/

section
variable {d : DataMem} {a : BitVec 64} {e : F192}

/-- An element's bytes from its limbs. -/
theorem f192_bytes (h : F192At d a e) : BytesAt d a e.toE.toBytes := fun i hi ↦ by
  have hl : e.toE.toBytes.length = 24 := NativeProver.Transcript.length_toBytes _
  have hi' : i < 24 := by omega
  obtain ⟨h0, h1, h2⟩ := h
  have hg : some (e.toE.toBytes[i]'hi) = some (e.toE.toBytes.getD i 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hw : ∀ {o : Nat} {w : BitVec 64}, KeccakF.WordAt d (a + BitVec.ofNat 64 o) w → ∀ t < 8,
      d.get? (a + BitVec.ofNat 64 (o + t)) = some (Sym.byteOf w t) := fun {o w} h t ht ↦ by
    have := h t (by simpa using ht)
    rw [addr_add] at this
    simpa using this
  refine Eq.trans ?_ hg.symm
  by_cases h8 : i < 8
  · have := hw (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0) i h8
    rw [Nat.zero_add] at this
    rw [this, (ProverX64V3Clmul.KeccakGkr.Prove.toE_bytes e h8).1]
  by_cases h16 : i < 16
  · have := hw (o := 8) h1 (i - 8) (by omega)
    rw [show 8 + (i - 8) = i by omega] at this
    rw [this, ← (ProverX64V3Clmul.KeccakGkr.Prove.toE_bytes e (t := i - 8) (by omega)).2.1, show 8 + (i - 8) = i by omega]
  · have := hw (o := 16) h2 (i - 16) (by omega)
    rw [show 16 + (i - 16) = i by omega] at this
    rw [this, ← (ProverX64V3Clmul.KeccakGkr.Prove.toE_bytes e (t := i - 16) (by omega)).2.2, show 16 + (i - 16) = i by omega]

/-- An element from its bytes. -/
theorem bytes_f192 (h : BytesAt d a e.toE.toBytes) : F192At d a e := by
  have hl : e.toE.toBytes.length = 24 := NativeProver.Transcript.length_toBytes _
  have hb : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = some (e.toE.toBytes.getD i 0) := fun i hi ↦ by
    rw [h i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
    simp only [List.length_map, List.length_range] at ht <;> simp only [List.getElem_map, List.getElem_range]
  · rw [hb t (by omega), (ProverX64V3Clmul.KeccakGkr.Prove.toE_bytes e ht).1]
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, hb _ (by omega), (ProverX64V3Clmul.KeccakGkr.Prove.toE_bytes e ht).2.1]
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, hb _ (by omega), (ProverX64V3Clmul.KeccakGkr.Prove.toE_bytes e ht).2.2]

theorem bytesAt_left {xs ys : List UInt8} (h : BytesAt d a (xs ++ ys)) : BytesAt d a xs := fun i hi ↦ by
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

theorem bytesAt_right {xs ys : List UInt8} {n : Nat} (h : BytesAt d a (xs ++ ys)) (hn : xs.length = n) : BytesAt d (a + BitVec.ofNat 64 n) ys := fun i hi ↦ by
  rw [addr_add, h (n + i) (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
  simp only [hn, Nat.add_sub_cancel_left]

end

/-! ## The polynomial and the return -/

section
variable [Host] {c : Call} {k : Nat} {sp : Sponge} {pf : List UInt8} {pv hq : VecHdr} {pts : List E} {σ : RtState} {Stp : MachineState → Prop}

omit [Host] in
/-- A static region that `bind` does not write has the entry's bytes: the coefficients and `G_SPILL`. -/
theorem Mem.reads [Kraken.Labels] {d : DataMem} (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) {q : BitVec 64}
    (hq' : InRange c.a.cf 72 q ∨ InRange (addrOf tabLabel) 16 q) : d.get? q = c.m.dmem.get? q := by
  have G := P.geo
  have key : ∀ r ∈ c.statics, (∀ r' ∈ stackRegion c.m (bindStack c.S) :: c.a.own, Apart r.1 r.2 r'.1 r'.2) → InRange r.1 r.2 q →
      d.get? q = c.m.dmem.get? q := fun r hr hap hin ↦ K.same P hr hin fun hw ↦ by
    obtain ⟨r', hr', hin'⟩ := P.w_static hw
    have hrS : r' ∈ c.statics := by
      simp only [Args.own, Call.statics, Args.extra, List.mem_cons, List.cons_append, List.nil_append] at hr' ⊢; tauto
    exact off_of_apart (a := r) (b := r') (G.nw r hr) (G.nw r' hrS) (hap r' hr') hin hin'
  rcases hq' with hq' | hq'
  · refine key (c.a.cf, 3 * f192Bytes) (by simp [Call.statics, Args.extra]) (fun r' hr' ↦ ?_) hq'
    have f := G.front
    have g := G.ps (c.a.cf, 3 * f192Bytes) (by simp [Args.extra])
    simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
    obtain ⟨⟨-, f1, -⟩, -, ⟨f2, f3, f4⟩, -⟩ := f
    simp only [Args.own, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    exacts [apart_symm (r := stackRegion c.m (bindStack c.S)) (b := (c.a.cf, 3 * f192Bytes)) f1, f4, f2, f3, g]
  · exact key (addrOf tabLabel, 16) (by simp [Call.statics]) G.tab hq'

/-- **`poly_eval`** (`30` to `166`, or to `181` when the point is full): the value is the polynomial at the challenge `r`. -/
theorem poly_step (hp : Placed code k) (P : c.Pre) {md : MachineData} (K : Mem c sp pf pv hq pts σ md.dmem) (V : Saved c md.dmem) (A : At c md)
    (h15 : reg md .r15 = c.a.vp) {r c0 c1 c2 : E} (hcs : c.cs = [c0, c1, c2]) (hr : BytesAt md.dmem c.a.out r.toBytes) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 166) ∧ pts.length < hq.cap.toNat ∨ st.pc = Host.addrOf (k + 181) ∧ pts.length = hq.cap.toNat) ∧
      Mem c sp pf pv hq pts σ st.data.dmem ∧ Saved c st.data.dmem ∧ At c st.data ∧ reg st.data .r15 = BitVec.ofNat 64 pts.length ∧
      BytesAt st.data.dmem c.a.out r.toBytes ∧ BytesAt st.data.dmem c.a.vp (LeanVM.Protocol.Verifier.polyEval [c0, c1, c2] r).toBytes)
      ⟨md, Host.addrOf (k + 30)⟩ := by
  have G := P.geo
  have hcfS : (c.a.cf, 3 * f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hvpS : (c.a.vp, f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hpaS : (c.a.pa, vecSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have houtS : (c.a.out, f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have htabS : (addrOf tabLabel, 16) ∈ c.statics := by simp [Call.statics]
  have f := G.front
  simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨⟨-, -, f1, -⟩, -, ⟨f2, -⟩, ⟨f3, f4⟩, -⟩ := f
  have f5 := G.ps (c.a.vp, f192Bytes) (by simp [Args.extra])
  have f6 := G.tab (c.a.vp, f192Bytes) (by simp [Args.own])
  have hcf : BytesAt md.dmem c.a.cf ([c0, c1, c2].flatMap E.toBytes) := fun i hi ↦ by
    have hi' : i < 72 := by rw [esBytes_length] at hi; exact hi
    rw [K.reads P (.inl (ProverAsm.Commit.X64.inRange_add _ hi'))]
    have := P.2.2.2.2.2.2.2.1
    rw [hcs] at this
    exact this i hi
  have hl : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  simp only [List.flatMap_cons, List.flatMap_nil] at hcf
  have b0 := bytesAt_left hcf
  have b1 := bytesAt_left (bytesAt_right hcf (hl _))
  have b2 := bytesAt_left (bytesAt_right (bytesAt_right hcf (hl _)) (hl _))
  rw [addr_add] at b2
  have htab : BytesAt md.dmem (addrOf tabLabel) spillBytes := fun i hi ↦ by
    rw [K.reads P (.inr (ProverAsm.Commit.X64.inRange_add _ hi))]
    exact P.2.2.2.2.1.1 i hi
  have word : ∀ {o : Nat} {x : BitVec 64}, o + 8 ≤ 16 → (spillBytes.drop o).take 8 = (List.range 8).map (Sym.byteOf x) →
      KeccakF.WordAt md.dmem (addrOf tabLabel + BitVec.ofNat 64 o) x := fun {o x} ho hx t ht ↦ by
    have hL : spillBytes.length = 16 := rfl
    have ht8 : t < 8 := by simpa using ht
    rw [addr_add, htab (o + t) (by rw [hL]; omega)]
    congr 1
    have e : ((spillBytes.drop o).take 8)[t]? = some (((List.range 8).map (Sym.byteOf x))[t]'ht) := by rw [hx]; exact List.getElem?_eq_getElem ht
    rw [List.getElem?_take_of_lt ht8, List.getElem?_drop, List.getElem?_eq_getElem (by rw [hL]; omega)] at e
    exact Option.some.inj e
  let a : PolyArgs := ⟨c.a.out, c.a.cf, c.a.vp, c.a.pa, ProverAsm.Mle.F192.ofE r, ProverAsm.Mle.F192.ofE c0, ProverAsm.Mle.F192.ofE c1, ProverAsm.Mle.F192.ofE c2⟩
  have hsub : ∀ e ∈ a.regions, e ∈ c.statics := fun e he ↦ by
    simp only [PolyArgs.regions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    exacts [houtS, hcfS, hvpS, hpaS, htabS]
  have PP : PolyPre a md :=
    { r14 := A.r14, r12 := A.r12, r15 := h15, rbx := A.rbx
      noWrap := fun e he ↦ G.nw e (hsub e he)
      mapped := fun e he i hi ↦ (K.firm P (hsub e he) (ProverAsm.Commit.X64.inRange_add _ hi)).1
      vpApart := fun e he ↦ by
        simp only [PolyArgs.others, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        exacts [f4, apart_symm (r := (c.a.cf, 3 * f192Bytes)) (b := (c.a.vp, f192Bytes)) f2, f3,
          apart_symm (r := (addrOf tabLabel, 16)) (b := (c.a.vp, f192Bytes)) f6]
      tab16 := P.2.2.2.2.1.2.1
      tabLo := by
        have := word (o := 0) (x := BitVec.ofNat 64 gSpillLo) (by decide) (by decide +kernel)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      tabHi := word (o := 8) (by decide) (by decide +kernel)
      rv := bytes_f192 hr, cv0 := bytes_f192 b0, cv1 := bytes_f192 b1, cv2 := bytes_f192 b2 }
  have hst : reg md .rsp = c.base := A.rsp
  refine poly_run hp PP (st := ⟨md, Host.addrOf (k + 30)⟩) rfl rfl fun st ⟨hval, hs, hk, hg, hg15, hdf, hpc⟩ ↦ .done _ ?_
  have hs : SameOutside md.dmem st.data.dmem (InRange c.a.vp 24) := hs
  have hpt := K.pt.1
  have hcapL := hq.cap.isLt
  have hle : pts.length ≤ hq.cap.toNat := hpt.2.2.2
  have e16 : (Sym.load 3 16 8).eval (penv a md) = BitVec.ofNat 64 pts.length := ProverX64V3Clmul.Trace.eval_load hpt.2.2.1
  have e0 : (Sym.load 3 0 8).eval (penv a md) = BitVec.ofNat 64 hq.cap.toNat :=
    ProverX64V3Clmul.Trace.eval_load (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hpt.1)
  have hvpW : ∀ q, InRange c.a.vp 24 q → c.Wr q := fun q h ↦ .inr (.inr (.inl h))
  have hoff : ∀ r ∈ c.statics, Apart c.a.vp 24 r.1 r.2 → ∀ q, InRange r.1 r.2 q → ¬ InRange c.a.vp 24 q := fun r hr h q hq' hc ↦
    off_of_apart (a := (c.a.vp, 24)) (b := r) (G.nw _ hvpS) (G.nw r hr) h hc hq'
  refine ⟨?_, K.write P hk hs hvpW (ProverAsm.Transcript.X64Tier.FsAt.keep K.ps.1 hs fun i hi ↦
      hoff (c.a.ps, psSize) (by simp [Call.statics]) f5 _ (ProverAsm.Commit.X64.inRange_add _ (show i < 288 by have : stateSize = 240 := rfl; omega))) K.gr,
    V.keep fun q hq' ↦ hs q (hoff _ List.mem_cons_self (apart_symm (r := stackRegion c.m (bindStack c.S)) (b := (c.a.vp, 24)) f1) q (P.saved_stk hq')),
    ⟨(hg .rsp (by simp)).trans A.rsp, hdf.trans A.df, (hg .rbx (by simp)).trans A.rbx, (hg .rbp (by simp)).trans A.rbp, (hg .r12 (by simp)).trans A.r12,
      (hg .r13 (by simp)).trans A.r13, (hg .r14 (by simp)).trans A.r14⟩, hg15.trans e16,
    ProverAsm.Transcript.X64Tier.BytesAt.keep hr hs fun i hi ↦ hoff _ houtS f4 _ (ProverAsm.Commit.X64.inRange_add _ (show i < 24 by rwa [hl] at hi)), ?_⟩
  · rw [e16, e0] at hpc
    by_cases h : pts.length = hq.cap.toNat
    · rw [ite_eq_left (by rw [h])] at hpc
      exact .inr ⟨hpc, h⟩
    · rw [ite_eq_right fun hc ↦ h (by
        have := congrArg BitVec.toNat hc
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this)] at hpc
      exact .inl ⟨hpc, by omega⟩
  · have e : a.horner.toE = LeanVM.Protocol.Verifier.polyEval [c0, c1, c2] r := by
      have h0 : ∀ x : E, (ProverAsm.Mle.F192.ofE x).toE = x := fun _ ↦ rfl
      simp only [a, PolyArgs.horner, toE_add, toE_mul, h0, LeanVM.Protocol.Verifier.polyEval, List.foldr_cons, List.foldr_nil, zero_mul, zero_add]
    rw [← e]
    exact f192_bytes hval

/-- **The push and the return** (`166`). -/
theorem ret_run (hp : Placed code k) (P : c.Pre) {md : MachineData} (K : Mem c sp pf pv hq pts σ md.dmem) (V : Saved c md.dmem) (A : At c md)
    (h15 : reg md .r15 = BitVec.ofNat 64 pts.length) (hroom : pts.length < hq.cap.toNat) {r v : E} (hr : BytesAt md.dmem c.a.out r.toBytes)
    (hv : BytesAt md.dmem c.a.vp v.toBytes) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf c.m ∧ rspOf st.data = rspOf c.m + 8#64 ∧ Mem c sp pf pv hq (pts ++ [r]) σ st.data.dmem ∧
      (∀ g, calleeSaved g = true → reg st.data g = reg c.m g) ∧ st.data.df = false ∧ BytesAt st.data.dmem c.a.out r.toBytes ∧
      BytesAt st.data.dmem c.a.vp v.toBytes) ⟨md, Host.addrOf (k + 166)⟩ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := P.nums
  have G := P.geo
  have hstkS : stackRegion c.m (bindStack c.S) ∈ c.statics := List.mem_cons_self
  have hvpS : (c.a.vp, f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hpaS : (c.a.pa, vecSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have houtS : (c.a.out, f192Bytes) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hpaN : c.a.pa.toNat + 24 ≤ 2 ^ 64 := G.nw _ hpaS
  have f := G.front
  simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
  obtain ⟨⟨-, -, -, f2, f3⟩, -, -, ⟨f4, -⟩, f5, -⟩ := f
  have hl : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  -- the next element
  have hbm : (hq.ptr, f192Bytes * hq.cap.toNat) ∈ hq.block f192Bytes := by
    unfold VecHdr.block
    rw [ite_eq_right fun hc ↦ by rw [hc] at hroom; exact absurd hroom (Nat.not_lt_zero _)]
    exact List.mem_singleton_self _
  obtain ⟨-, hbM, hbN⟩ := K.pt.2.1 _ hbm
  have hbN : hq.ptr.toNat + 24 * hq.cap.toNat ≤ 2 ^ 64 := hbN
  let el := hq.ptr + BitVec.ofNat 64 (24 * pts.length)
  have eel : el.toNat = hq.ptr.toNat + 24 * pts.length := Sym.toNat_add_ofNat _ _ (by omega)
  have subE : ∀ r : Region, Apart r.1 r.2 hq.ptr (f192Bytes * hq.cap.toNat) → Apart r.1 r.2 el 24 := fun r h ↦ by
    have h : Apart r.1 r.2 hq.ptr (24 * hq.cap.toNat) := h
    unfold Apart at h ⊢
    rw [eel]
    omega
  have hbap : ∀ r ∈ c.statics, 0 < r.2 → Apart r.1 r.2 el 24 := fun r hr h0 ↦ subE r (K.apart P hr h0 _ (List.mem_append_right _ hbm))
  have eB : (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := Fragment.sub_toNat n1
  have hBS : bindStack c.S = 48 + addScalarStack c.S := rfl
  have subF : ∀ r : Region, Apart (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 r.1 r.2 → Apart c.base 48 r.1 r.2 := fun r h ↦ by
    have h : Apart (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) r.1 r.2 := h
    unfold Apart at h ⊢
    rw [eB, hBS] at h
    omega
  have hfr : ∀ q, InRange c.base 48 q → InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 q := fun q hq' ↦ by
    rw [Sym.inRange_iff (by omega)] at hq'
    exact P.stk_iff.mpr (by omega)
  have hfrM : ∀ j < 48, (md.dmem.get? (c.base + BitVec.ofNat 64 j)).isSome := fun j hj ↦ (K.firm P hstkS (hfr _ (ProverAsm.Commit.X64.inRange_add _ hj))).1
  let env0 := Env.ofMachine md [(c.base, 48), (c.a.pa, 24), (c.a.out, 24), (el, 24)] (fun _ ↦ 0) 0
  let vars : Nat → BitVec 64 := fun j ↦ if j = 0 then reg c.m .rbx else if j = 1 then reg c.m .r12 else if j = 2 then reg c.m .r13 else
    if j = 3 then reg c.m .r14 else if j = 4 then reg c.m .r15 else env0.load 0 40 8
  let env := Env.ofMachine md [(c.base, 48), (c.a.pa, 24), (c.a.out, 24), (el, 24)] vars 0
  have hwf : env.WFRo := by
    refine ProverAsm.Commit.X64.wfro_of (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · simp only [env, Env.ofMachine, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [show c.base.toNat + 48 ≤ 2 ^ 64 by omega, hpaN, G.nw _ houtS, show el.toNat + 24 ≤ 2 ^ 64 by omega]
    · simp only [env, Env.ofMachine, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact fun t ht ↦ hfrM t ht
      · exact fun t ht ↦ (K.firm P hpaS (ProverAsm.Commit.X64.inRange_add _ ht)).1
      · exact fun t ht ↦ (K.firm P houtS (ProverAsm.Commit.X64.inRange_add _ ht)).1
      · intro t ht
        have ht : t < 24 := ht
        show (md.dmem.get? (hq.ptr + BitVec.ofNat 64 (24 * pts.length) + BitVec.ofNat 64 t)).isSome
        rw [addr_add]
        exact hbM _ (show _ < 24 * _ by omega)
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        exacts [subF _ f2, subF _ f3, subF (el, 24) (hbap _ hstkS (Nat.succ_pos _))]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        exacts [f5, hbap _ hpaS (Nat.succ_pos _)]
      · obtain rfl := List.mem_singleton.mp hx
        exact hbap _ houtS (Nat.succ_pos _)
  have hlp : env.load 1 8 8 = hq.ptr := (ProverX64V3Clmul.Trace.eval_load (env := env) (r := 1) (off := 8) K.pt.1.2.1).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have m0 : Match env (init [48, 24, 24, 24] [(.rsp, .ptr 0 0), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)] [] []
      [(.bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 8)), 3, 0)]) md := by
    refine match_ofMachine (m := md) (regions := [(c.base, 48), (c.a.pa, 24), (c.a.out, 24), (el, 24)]) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨A.rsp.trans (BitVec.add_zero _).symm, A.rbx.trans (BitVec.add_zero _).symm, A.r14.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (env.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg md .r15) (BinOp.apply .mul .W64 (reg md .r15) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) = el + BitVec.ofInt 64 0
    rw [hlp, h15]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [el, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    simp
    omega
  have m1 : Match env retS md :=
    { m0 with
      known := fun w hw i hi ↦ by
        simp only [retS, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact V (0, .rbx) (by simp [saves]) i hi
        · exact V (8, .r12) (by simp [saves]) i hi
        · exact V (16, .r13) (by simp [saves]) i hi
        · exact V (24, .r14) (by simp [saves]) i hi
        · exact V (32, .r15) (by simp [saves]) i hi
        · have hi : i < 8 := hi
          have e := byteOf_load (env := env0) (r := 0) (off := 40) (n := 8) (t := i) hi (by decide)
          show md.dmem.get? (c.base + BitVec.ofNat 64 (40 + i)) = some (Sym.byteOf (env0.load 0 40 8) i)
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hfrM (40 + i) (by omega))
          have e : Sym.byteOf (env0.load 0 40 8) i = (md.dmem.get? (c.base + BitVec.ofNat 64 (40 + i))).getD 0 := e
          rw [e, hw]
          rfl }
  have hretA : Int64.ofBitVec (env0.load 0 40 8) = retOf c.m := by
    have hbr : ∀ j < 8, c.base + BitVec.ofNat 64 (40 + j) = rspOf c.m + BitVec.ofNat 64 j := fun j _ ↦ by
      have : c.base + BitVec.ofNat 64 40 = rspOf c.m := BitVec.sub_add_cancel _ _
      rw [← addr_add, this]
    have hin : ∀ j < 8, InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 (rspOf c.m + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [← hbr j hj]
      exact hfr _ (ProverAsm.Commit.X64.inRange_add _ (by omega))
    refine ProverAsm.Runtime.X64.PoolInit.retOf_load (fun j hj ↦ (P.firm hstkS (hin j hj)).1) fun j hj ↦ ?_
    show md.dmem.get? (c.base + BitVec.ofNat 64 (40 + j)) = _
    rw [hbr j hj]
    have hN : (rspOf c.m + BitVec.ofNat 64 j).toNat = (rspOf c.m).toNat + j := Sym.toNat_add_ofNat _ _ (by omega)
    refine K.same P hstkS (hin j hj) fun hw ↦ ?_
    rcases hw with hw | ⟨r', hr', hw⟩
    · have := P.scratch_iff.mp hw
      omega
    · have hap : Apart (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 r'.1 r'.2 := by
        have f' := (List.pairwise_cons.mp G.front).1
        have g' := G.ps _ List.mem_cons_self
        simp only [Args.own, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl
        exacts [f' _ (by simp [Args.extra]), f' _ (by simp [Args.extra]), f' _ (by simp [Args.extra]), g']
      have hrS : r' ∈ c.statics := by
        simp only [Args.own, Call.statics, Args.extra, List.mem_cons, List.cons_append, List.nil_append] at hr' ⊢; tauto
      exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := r') (G.nw _ hstkS) (G.nw r' hrS) hap (hin j hj) hw
  obtain ⟨cs, Sy, w, rg, wr, we, wl⟩ := retChk_run
  refine walk_then hp w hwf ⟨trivial, trivial⟩ (st := ⟨md, Host.addrOf (k + 166)⟩) rfl m1 ⟨fun st ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have g : ∀ {x : Reg64} {s : Sym}, (x, s) ∈ retRegs → reg st.data x = s.eval env := fun {x s} hx ↦ hm.regs x _ (rg _ hx)
  have e2 : (c.a.pa + 16#64).toNat = c.a.pa.toNat + 16 := Sym.toNat_add_ofNat _ 16 (by omega)
  have hs : SameOutside md.dmem st.data.dmem fun q ↦ InRange (c.a.pa + 16#64) 8 q ∨ InRange el 24 q :=
    (hm.sameOutside_within hwf wr).mono fun q ⟨x, hx, b', sz, hb', h1, h2⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c.a.pa, 24) = some (b', sz) from hb'))
        refine .inl ?_
        rw [Sym.inRange_iff (by omega)]
        simp only at h1 h2
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (el, 24) = some (b', sz) from hb'))
        refine .inr ?_
        rw [Sym.inRange_iff (by omega)]
        simp only at h1 h2
        omega
  have hlen : WordAt st.data.dmem (c.a.pa + 16#64) 8 (pts.length + 1) := by
    have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write (show env.regions[1]? = some (c.a.pa, 24) from rfl) (o := 16) (n := 8) (by decide) (wroteAt_get wl))
    have e : ((Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval env).toNat = pts.length + 1 := by
      show (BinOp.apply .add .W64 (reg md .r15) (BitVec.ofNat 64 1)).toNat = _
      rw [h15]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [e] at this
  have hel : BytesAt st.data.dmem el r.toBytes := fun i hi ↦ by
    have hi' : i < 24 := by rwa [hl] at hi
    have hb := hm.bytesAt_write (show env.regions[3]? = some (el, 24) from rfl) (o := 8 * (i / 8)) (n := 8) (by omega) (wroteAt_get (we (i / 8) (by omega)))
      (i % 8) (by rw [List.length_map, List.length_range]; omega)
    rw [List.getElem_map, List.getElem_range, addr_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
    rw [hb]
    have e := byteOf_load (env := env) (r := 2) (off := 8 * (i / 8)) (n := 8) (t := i % 8) (by omega) (by decide)
    rw [show 8 * (i / 8) + i % 8 = i by omega] at e
    refine congrArg some (e.trans ?_)
    show (md.dmem.get? (c.a.out + BitVec.ofNat 64 i)).getD 0 = _
    rw [hr i hi]
    rfl
  have hkeep : ∀ rg ∈ c.statics, 0 < rg.2 → Apart rg.1 rg.2 c.a.pa vecSize → ∀ q, InRange rg.1 rg.2 q → st.data.dmem.get? q = md.dmem.get? q :=
    fun rg hrg h0 hap q hin ↦ hs q fun hc ↦ by
      rcases hc with hc | hc
      · refine off_of_apart (a := rg) (b := (c.a.pa, vecSize)) (G.nw rg hrg) (G.nw _ hpaS) hap hin ?_
        rw [Sym.inRange_iff (by omega)] at hc
        show InRange c.a.pa 24 q
        rw [Sym.inRange_iff hpaN]
        omega
      · exact off_of_apart (a := rg) (b := (el, 24)) (G.nw rg hrg) (show el.toNat + 24 ≤ _ by omega) (hbap rg hrg h0) hin hc
  refine ⟨hpc.trans hretA, ?_, K.push P hroom (hm.kept_ro hwf) hs hlen hel, fun x hx ↦ ?_, hm.df.trans A.df, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · refine (g (x := .rsp) (s := .ptr 0 48) (by simp [retRegs])).trans ?_
    show c.base + BitVec.ofInt 64 48 = _
    have : c.base + BitVec.ofNat 64 40 = rspOf c.m := BitVec.sub_add_cancel _ _
    rw [← this, show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  · have hx := calleeSaved_mem hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g (x := .rbx) (s := .var 0) (by simp [retRegs])
    · exact (g (x := .rbp) (s := .reg .rbp) (by simp [retRegs])).trans A.rbp
    · exact g (x := .r12) (s := .var 1) (by simp [retRegs])
    · exact g (x := .r13) (s := .var 2) (by simp [retRegs])
    · exact g (x := .r14) (s := .var 3) (by simp [retRegs])
    · exact g (x := .r15) (s := .var 4) (by simp [retRegs])
  · exact (hkeep (c.a.out, f192Bytes) houtS (Nat.succ_pos _) (apart_symm (r := (c.a.pa, vecSize)) (b := (c.a.out, f192Bytes)) f5) _
      (ProverAsm.Commit.X64.inRange_add _ (show i < 24 by rwa [hl] at hi))).trans (hr i hi)
  · exact (hkeep (c.a.vp, f192Bytes) hvpS (Nat.succ_pos _) f4 _ (ProverAsm.Commit.X64.inRange_add _ (show i < 24 by rwa [hl] at hi))).trans (hv i hi)

/-! ## The function -/

/-- **`bind`, for any stops of its callees.** -/
theorem bind_run (hp : Placed code k) (P : c.Pre) (hD : DuplexSpec)
    (hA : ∀ σ sponge proof openings h x, proof.length < 2 ^ 61 →
      SpecVia Stp (Kraken.label! addScalarSym) (AddScalarPre c.rt c.S σ sponge proof openings h x) (AddScalarPost c.rt c.S σ sponge proof openings h x))
    (hG : ∀ σ h, SpecVia Stp (Kraken.label! f192GrowOneSym)
      (fun m ↦ ProverAsm.Statement.RawVec.GrowOnePreFor f192Bytes c.rt (addScalarStack c.S) σ h m ∧ GrowFits f192Bytes h)
      (ProverAsm.Statement.RawVec.GrowOnePostFor f192Bytes 8 c.rt (addScalarStack c.S) σ h))
    (hl : c.proof.length + 24 < 2 ^ 61) (hfit : GrowFits f192Bytes c.hp) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf c.m ∧ rspOf st.data = rspOf c.m + 8#64 ∧
      BindPost c.rt c.S c.σ c.a c.sponge c.proof c.openings c.h c.cs c.pt c.hp c.m st.data) ∨ Stp st) ⟨c.m, Host.addrOf (k + 0)⟩ := by
  obtain ⟨c0, c1, c2, hcs⟩ : ∃ c0 c1 c2, c.cs = [c0, c1, c2] := List.length_eq_three.mp P.2.2.2.2.2.2.1
  have hL : ∀ x : E, x.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  have hcf : ∀ {sp pf pv hq pts σ} {d : DataMem}, Mem c sp pf pv hq pts σ d → BytesAt d (c.a.cf + BitVec.ofNat 64 24) c1.toBytes ∧
      BytesAt d (c.a.cf + BitVec.ofNat 64 48) c2.toBytes := fun {sp pf pv hq pts σ d} K ↦ by
    have hcf : BytesAt d c.a.cf ([c0, c1, c2].flatMap E.toBytes) := fun i hi ↦ by
      have hi' : i < 72 := by rw [esBytes_length] at hi; exact hi
      rw [K.reads P (.inl (ProverAsm.Commit.X64.inRange_add _ hi'))]
      have := P.2.2.2.2.2.2.2.1
      rw [hcs] at this
      exact this i hi
    simp only [List.flatMap_cons, List.flatMap_nil] at hcf
    have b2 := bytesAt_left (bytesAt_right (bytesAt_right hcf (hL _)) (hL _))
    rw [addr_add] at b2
    exact ⟨bytesAt_left (bytesAt_right hcf (hL _)), b2⟩
  have at_ : ∀ {st : MachineState} {j : Nat}, st.pc = Host.addrOf (k + j) → st = ⟨st.data, Host.addrOf (k + j)⟩ := fun {st j} h ↦ by
    cases st; simp only at h; rw [h]
  refine Eventually.bind (push_run hp P) fun st1 ⟨hpc1, K1, V1, A1, h15, hdx⟩ ↦ ?_
  rw [at_ hpc1]
  refine Eventually.bind (add_run hp P hA K1 V1 A1 add1_ok hdx (by decide) (hcf K1).1 (by omega)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, σ2, pv2, K2, V2, A2, h15b⟩ | h2
  swap
  · exact .done _ (.inr h2)
  rw [at_ hpc2]
  refine Eventually.bind (add_run hp P hA K2 V2 A2 add2_ok A2.r12 (by decide) (hcf K2).2 (by rw [List.length_append, hL]; omega)) fun st3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, σ3, pv3, K3, V3, A3, h15c⟩ | h3
  swap
  · exact .done _ (.inr h3)
  rw [at_ hpc3]
  refine Eventually.bind (draw_run hp P hD K3 V3 A3) fun st4 ⟨hpc4, K4, V4, A4, h15d, hr4⟩ ↦ ?_
  rw [at_ hpc4]
  refine Eventually.bind (poly_step hp P K4 V4 A4 (h15d.trans (h15c.trans (h15b.trans h15))) hcs hr4) fun st5 ⟨hpc5, K5, V5, A5, h15e, hr5, hv5⟩ ↦ ?_
  have hdr : Prove.drive (ProverAsm.Model.KeccakGkr.Layer.bindRound c.cs) c.sponge c.proof =
      some (((sampled (observed (observed c.sponge c1) c2)).1, LeanVM.Protocol.Verifier.polyEval [c0, c1, c2] (sampled (observed (observed c.sponge c1) c2)).1),
        (sampled (observed (observed c.sponge c1) c2)).2, c.proof ++ c1.toBytes ++ c2.toBytes) := by
    rw [hcs]; exact drive_bindRound c0 c1 c2 c.sponge c.proof
  rcases hpc5 with ⟨hpc5, hroom⟩ | ⟨hpc5, hfull⟩
  · rw [at_ hpc5]
    exact (ret_run hp P K5 V5 A5 h15e hroom hr5 hv5).mono fun st6 ⟨e1, e2, K6, e3, e4, e5, e6⟩ ↦
      .inl ⟨e1, e2, K6.post P hdr e3 e4 e5 e6 (.inl ⟨hroom, rfl⟩)⟩
  · rw [at_ hpc5]
    refine Eventually.bind (grow_run hp P hG K5 V5 A5 hfull hfit) fun st6 h6 ↦ ?_
    rcases h6 with ⟨hpc6, σ6, hq6, hcap, K6, V6, A6, h15f, hsm⟩ | h6
    swap
    · exact .done _ (.inr h6)
    rw [at_ hpc6]
    have keep : ∀ {a : BitVec 64} {x : E}, (∀ q, InRange a 24 q → InRange c.a.out 24 q ∨ InRange c.a.vp 24 q) → BytesAt st5.data.dmem a x.toBytes →
        BytesAt st6.data.dmem a x.toBytes := fun {a x} ha hx i hi ↦
      (hsm _ (ha _ (ProverAsm.Commit.X64.inRange_add _ (show i < 24 by rwa [hL] at hi)))).trans (hx i hi)
    exact (ret_run hp P K6 V6 A6 (h15f.trans h15e) (by rw [hcap]; omega) (keep (fun _ ↦ .inl) hr5) (keep (fun _ ↦ .inr) hv5)).mono
      fun st7 ⟨e1, e2, K7, e3, e4, e5, e6⟩ ↦ .inl ⟨e1, e2, K7.post P hdr e3 e4 e5 e6 (.inr ⟨hfull, hcap⟩)⟩

omit [Host] in
/-- **`bind` meets its contract** (`BindCorrect`): placed, its callees' contracts give its own. -/
theorem bind_correct : BindCorrect := by
  intro _ k hp rt S hA hD hG σ a sponge proof openings h cs pt hq h1 h2 m hm
  have hl : Kraken.label! bindLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl]
  refine ProverAsm.Commit.X64.Keep.untied (.refl _) (bind_run (c := ⟨rt, S, σ, a, sponge, proof, openings, h, cs, pt, hq, m⟩) hp hm hD
    (fun σ sponge proof openings h x hx ↦ ProverAsm.Commit.X64.Keep.tied_place (by simp [bindStage]) (hA σ sponge proof openings h x hx))
    (fun σ h ↦ ProverAsm.Commit.X64.Keep.tied_place (by simp [bindStage]) (hG σ h)) h1 h2)

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind

#guard_axioms ProverX64V3Clmul.KeccakGkr.Layer.Bind.bind_correct
