module

public import ProverAsm.Bus.X64.Fams.Msg.Search
public import ProverAsm.Witness.X64.Tramp.Stream
public import Elf.X64.Sym.Cfg.Call2

/-!
# `fold_and_message_scalar`'s task: the copy's outer memory and its calls of `memcpy`

From the final store on, the task copies its rows from the stage to the output: two `memcpy` calls
and a loop of streaming stores. A callee's writes must lie in the outer memory or in the calling cut's
regions, so along the copy the outer memory is the stack below the frame and the task's rows in the
output (`OC`, `AtC`); `AtM` widens to it (`atC_of`), no region but the copy's destination being in
the output.

`mcall`: a call of `memcpy` from a cut with the regions `baseRs 712` (and read-only ones past them) to
the next with `baseRs 712`, its destination in the output, its source in the stage. The callee's stack
lies below the return slot (`Sm + 3840 ≤ S`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_low)
open ProverAsm.Witness.X64.Tramp (Copied)
open ProverAsm.Model.Gkr

@[expose] public section

/-- The copy's outer memory: the stack below the frame and the task's rows at the output `o`. -/
def OC (S : Nat) (o : BitVec 64 × Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  Out S m0 a ∨ InRange o.1 o.2 a

/-- At a cut of the copy: `AtM`'s facts, the outer memory `OC`. -/
abbrev AtC [Host] (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index S k : Nat) (m0 : MachineData)
    (c : Cut2) (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 48 (OC S (famsOut dst r eq values rows pairs identity identityPairs index) m0)
    (Hw pairs rows identity values r identityPairs eq dst index m0) c
    (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
      TQ pairs rows index m0 g ∧ MQ values r identity index g d ∧ Q g d) g st

end

/-- **A wider outer memory**, no region but the born ones in it. -/
public theorem at2_widen [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out Out' : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz Out H c P g st) (hO : ∀ a, Out a → Out' a)
    (hc : ∀ r b n, (c.regions g)[r]? = some (b, n) → r ∉ c.born → ∀ i < n, ¬Out' (b + BitVec.ofNat 64 i)) :
    At2 k m0 fsz Out' H c P g st :=
  { hA with
    frame := hA.frame.mono fun a h => h.imp_right fun h => h.imp_right fun h => h.imp_left (hO a)
    outer := hc
    born := fun r hr b n hb i hi => (hA.born r hr b n hb i hi).imp_left (hO _) }

public section
variable [Host] {rt : Runtime} {S Sm pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- A byte of the task's rows is of the output's kind. -/
theorem out_kb (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) {a : BitVec 64}
    (h : InRange (famsOut dst r eq values rows pairs identity identityPairs index).1
      (famsOut dst r eq values rows pairs identity identityPairs index).2 a) :
    KB S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (.out 1) a := by
  have hnw := (hpre.1.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).2.1
  exact ⟨_, rfl, (inRange_iff hnw).mp h⟩

/-- **A range of a kind apart from the output's** misses the task's rows. -/
theorem not_rows (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {kd : Kd} (hk : kd.apart (.out 1) = true) {b : BitVec 64} {n : Nat}
    (hin : InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 kd b n) {i : Nat}
    (hi : i < n) :
    ¬InRange (famsOut dst r eq values rows pairs identity identityPairs index).1
      (famsOut dst r eq values rows pairs identity identityPairs index).2 (b + BitVec.ofNat 64 i) := fun h =>
  kb_disj hpre.1 (labs_ok hpre) hS hk (hin.2.2 i hi) (out_kb hpre h)

/-- **`AtM` widens to `AtC`** at a cut whose regions not born are of kinds apart from the output's. -/
theorem atC_of (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {c : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtM pairs rows identity values r identityPairs eq dst index S k m0 c Q g st)
    (hk : ∀ (j : Nat) b n, (c.regions g)[j]? = some (b, n) → j ∉ c.born → ∃ kd, kd.apart (.out 1) = true ∧
      InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 kd b n) :
    AtC pairs rows identity values r identityPairs eq dst index S k m0 c Q g st :=
  at2_widen hA (fun _ h => .inl h) fun j b n hb hj i hi h => h.elim (hA.outer j b n hb hj i hi) fun h => by
    obtain ⟨kd, hkd, hin⟩ := hk j b n hb hj
    exact not_rows hpre hS hkd hin hi h

/-- **A call of `memcpy`** from `A` (its regions `baseRs 712` and read-only ones, each of a kind apart
from the output's and from the callee's stack) to `B` (`baseRs 712`): `len` bytes from `src` in the
stage to `dst` in the task's rows; at `B` the facts `Q'` from the copy and the memory the walk and the
callee kept. -/
theorem mcall (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 3840 ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OC S (famsOut dst r eq values rows pairs identity identityPairs index) m0)
      (Hw pairs rows identity values r identityPairs eq dst index m0) A
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧ Q g d) g st)
    (hAr : A.rs.take 17 = baseRs 712) (hBr : B.rs = baseRs 712)
    (hAk : ∀ (j : Nat) b n, (A.regions g)[j]? = some (b, n) → ∃ kd, kd.apart (.out 1) = true ∧
      kd.apart (.stk 3840 S) = true ∧
      InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 kd b n)
    {al : List (Sym × Nat × Int)} (hBal : B.aliases = (.ptr 7 (-8), 8, 0) :: envAl ++ al)
    (hBbd : B.bounds = alignB ++ [])
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {limB : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B 17 Sy (limB ++ [(8, 0, 8)]) [] [] = true) (hlim : limOk limB = true)
    (hkeep : (List.range 14).all (fun j => σ.lookup (18 + j) == none) = true)
    (hcov : (A.dirty ++ limB).all (covered σ [] A B) = true)
    (hrsp : rspOf st1.data = g 23) {dst' src : BitVec 64} {len : Nat}
    (hdi : reg st1.data .rdi = dst') (hsi : reg st1.data .rsi = src) (hdx : (reg st1.data .rdx).toNat = len)
    (hdl : (famsOut dst r eq values rows pairs identity identityPairs index).1.toNat ≤ dst'.toNat ∧
      dst'.toNat + len ≤ (famsOut dst r eq values rows pairs identity identityPairs index).1.toNat +
        (famsOut dst r eq values rows pairs identity identityPairs index).2 ∨ (len = 0 ∧ dst'.toNat = 0))
    (hsl : (rspOf m0).toNat - 3120 ≤ src.toNat ∧ src.toNat + len ≤ (rspOf m0).toNat - 48)
    (hal : ∀ d, Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0
        (gOf σ (A.envAt k g st.data)) d → ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) d) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : ∀ d2 : MachineData, Copied st1.data.dmem d2.dmem dst' src len →
      (∀ a, ¬InRange dst' len a → ¬((rspOf m0).toNat - 3840 - Sm ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 3840) →
        d2.dmem.get? a = st1.data.dmem.get? a) →
      (∀ a, ¬InLim (A.envAt k g st.data) (limB ++ [(8, 0, 8)]) a → ¬InRange dst' len a →
        ¬((rspOf m0).toNat - 3840 - Sm ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 3840) →
        d2.dmem.get? a = st.data.dmem.get? a) →
      Q' (gOf σ (A.envAt k g st.data)) d2) :
    Eventually C.tr (fun st2 =>
      At2 k m0 48 (OC S (famsOut dst r eq values rows pairs identity identityPairs index) m0)
        (Hw pairs rows identity values r identityPairs eq dst index m0) B
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧ Q' g d)
        (gOf σ (A.envAt k g st.data)) st2) st1 := by
  let env := A.envAt k g st.data
  have hB := hA.p.1
  have hf := hA.fixed
  have hst := TaskPre.stack hpre.1
  have t23 := g23_toNat hpre hS hf hB.g22 hB.g23
  have ersp : (rspOf st1.data).toNat = (rspOf m0).toNat - 3840 := by rw [hrsp, t23]
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h18, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, -⟩, -⟩ := hok'
  have hlim' : limOk (limB ++ [(8, 0, 8)]) = true := by
    simp only [limOk, List.all_append, Bool.and_eq_true] at hlim ⊢; exact ⟨hlim, rfl⟩
  have hso1 : ∀ a, ¬InLim env (limB ++ [(8, 0, 8)]) a → st1.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha => hm.sameOutside_within hA.wf hw a ha
  have hout := hpre.1.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hnwO := hout.2.1
  unfold NoWrap at hnwO
  have hapO := hout.2.2
  -- the copy's ranges
  have hdf : NoWrap dst' len ∧ Mapped m0.dmem dst' len := by
    rcases hdl with h | ⟨rfl, h⟩
    · refine ⟨by unfold NoWrap; omega, fun i hi => ?_⟩
      have := hout.1 (dst'.toNat - (famsOut dst r eq values rows pairs identity identityPairs index).1.toNat + i)
        (by omega)
      rwa [show (famsOut dst r eq values rows pairs identity identityPairs index).1 +
          BitVec.ofNat 64 (dst'.toNat - (famsOut dst r eq values rows pairs identity identityPairs index).1.toNat + i) =
          dst' + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
    · exact ⟨by unfold NoWrap; omega, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hsf : InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (.stk 48 3120)
      src len := inK_stk hpre.1 (by omega) (by omega) (by omega) (by omega) hsl.2
  have hS0 := TaskPre.rsp_sub_toNat hpre.1 (le_refl S)
  have hsc1 : ∀ {a : BitVec 64}, scratch st1.data Sm a ↔
      (rspOf m0).toNat - 3840 - Sm ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 3840 := fun {a} => by
    have e : (rspOf st1.data - BitVec.ofNat 64 Sm).toNat = (rspOf m0).toNat - 3840 - Sm := by
      rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), ersp]
    unfold scratch
    rw [inRange_iff (by rw [e]; omega), e]
    omega
  have hdO : ∀ {a : BitVec 64}, InRange dst' len a →
      (famsOut dst r eq values rows pairs identity identityPairs index).1.toNat ≤ a.toNat ∧
        a.toNat < (famsOut dst r eq values rows pairs identity identityPairs index).1.toNat +
          (famsOut dst r eq values rows pairs identity identityPairs index).2 := fun {a} h => by
    have hnw := hdf.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at h
    rcases hdl with h' | h'
    · omega
    · omega
  have hstk : ∀ {a : BitVec 64}, (rspOf m0).toNat - 3840 - Sm ≤ a.toNat → a.toNat < (rspOf m0).toNat - 3840 →
      Out S m0 a := fun h1 h2 => (TaskPre.Out_iff hpre.1 (by omega)).mpr ⟨by omega, by omega⟩
  have hcw : ∀ a, CopyMem Sm st1.data a → scratchRet m0 S a ∨ InRegions (outs pairs rows identity values r identityPairs eq dst index m0) a := by
    intro a h
    rcases h with h | h
    · rw [hdi, hdx] at h
      exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (inRange_iff hnwO).mpr (hdO h)⟩
    · refine .inl ?_
      have e : (rspOf st1.data - BitVec.ofNat 64 Sm).toNat = (rspOf m0).toNat - 3840 - Sm := by
        rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), ersp]
      unfold scratchRet at h ⊢
      rw [inRange_iff (by rw [e]; omega), e] at h
      rw [inRange_iff (by rw [hS0]; omega), hS0]
      omega
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ DataRule rt (CopyMem Sm st1.data) st1.data := by
    have hsk : ∀ n, n ≤ Sm → StackOk st1.data n := fun n hn => by
      have e : (rspOf st1.data - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - 3840 - n := by
        rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), ersp]
      obtain ⟨hm', -⟩ := TaskPre.stack_part hpre.1 (by omega) hk0 (b := rspOf st1.data - BitVec.ofNat 64 n)
        (n := n + 8) (by rw [e]; omega) (by rw [e]; omega)
      exact ⟨by omega, by omega, hm'⟩
    have hsr : ∀ a, scratch m0 S a → scratchRet m0 S a := fun a h => by
      unfold scratchRet; unfold scratch at h; unfold InRange at h ⊢; omega
    have h16 : (rspOf m0).toNat % 16 = 8 := hpre.1.2.2.1
    refine ⟨?_, hsk Sm le_rfl, hpre.2.2.2.2.2.2.2.2.2.2.2.sub (.of (by rw [ersp]; omega) ((hm.df).trans hB.df))
      (fun a ha => (hso1 a fun h => ha ((lim_wr hpre hS hAr hB hf hlim' h).imp_left (hsr a))).trans
        (hB.mem a fun h => ha (h.imp_left (hsr a)))) hcw⟩
    unfold MemcpyPre
    dsimp only
    rw [hdi, hsi, hdx]
    refine ⟨hsk 0 (by omega), hdf.2.of_kept hk0, hsf.2.1.of_kept hk0, hdf.1, hsf.1, ?_, ?_⟩
    · unfold Apart
      rcases hdl with h | h
      · have := hapO; unfold Apart at this; rw [hS0] at this; omega
      · omega
    · unfold Apart
      rw [ersp]
      rcases hdl with h | h
      · have := hapO; unfold Apart at this; rw [hS0] at this; omega
      · omega
  refine Eventually.monoR (At2.callR (tr := C.tr) hA hm hpc (SpecW.specR hcpy) ⟨hPc, fun q hq => WIn.sub (W := TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0) q (hcw q hq)⟩ hi (σ := σ) (res := []) (resM := []) (p := 17)
    (lim := limB ++ [(8, 0, 8)]) (clim := []) (cp := []) (H' := Hw pairs rows identity values r identityPairs eq dst index m0)
    (P' := fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧ Q' g d)
    (Rc := fun a => scratch st1.data Sm a ∨ InRange dst' len a) hok fun st2 hq => ?_) fun st2 h => h
  obtain ⟨hcp, hso2, hkept2, hsaved⟩ := Copied.of_memcpy hq.1 (by rw [hsi, hdx]; exact hsf.2.1.of_kept hk0)
    (fun j hj h => by
      rw [hdx] at hj
      rw [hdi] at h
      have := hsc1.mp h
      have hnw := hdf.1
      unfold NoWrap at hnw
      rw [toNat_add_ofNat _ _ (by omega)] at this
      rcases hdl with h' | h'
      · have := hapO; unfold Apart at this; rw [hS0] at this; omega
      · omega)
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso2
  have hg : gC σ [] [] env st2.data = gOf σ env := rfl
  -- what changed
  have hch : ∀ a, ¬InLim env (limB ++ [(8, 0, 8)]) a → ¬InRange dst' len a →
      ¬((rspOf m0).toNat - 3840 - Sm ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 3840) →
      st2.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 h3 => by
    rw [hso2 a fun h => h.elim h2 fun h => h3 (hsc1.mp h), hso1 a h1]
  have hv : (A.envAt k g st.data).vars = g := rfl
  have keep : ∀ j, 18 ≤ j → j < 32 → gOf σ env j = g j := fun j h1 h2 => by
    have := List.all_eq_true.mp hkeep (j - 18) (List.mem_range.mpr (by omega))
    rw [beq_iff_eq, show 18 + (j - 18) = j by omega] at this
    rw [gOf_keep this]; rfl
  have low : ∀ j < 18, gOf σ env j = g j := fun j hj => by rw [gOf_low h18 hj]; rfl
  have hf' : Fixed m0 48 (gOf σ env) := hf.of_low low
  have hB' : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 (gOf σ env) st2.data := by
    refine ⟨hq.2, fun a ha => ?_,
      by rw [keep 22 (by omega) (by omega), low 17 (by omega)]; exact hB.g22,
      by rw [keep 23 (by omega) (by omega), keep 22 (by omega) (by omega)]; exact hB.g23,
      fun j hj => by rw [keep (18 + j) (by omega) (by omega)]; exact hB.lab j hj,
      fun j hj => by rw [keep (24 + j) (by omega) (by omega)]; exact hB.obj j hj,
      by rw [keep 31 (by omega) (by omega)]; exact hB.lb⟩
    rw [hch a (fun h => ha (lim_wr hpre hS hAr hB hf hlim' h))
      (fun h => ha (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        (inRange_iff hnwO).mpr (hdO h)⟩))
      (fun h => ha (.inl ((scratch_iff hpre).mpr ⟨by omega, by omega⟩)))]
    exact hB.mem a ha
  refine ⟨⟨fun a ha => ?_, fun a h => ?_, fun j b len' hb t ht h => ?_, hkept2, hsaved⟩, (fun c hc => by cases hc),
    fresh2_none (by rw [hBr]; decide), ?_, ?_, ?_, hB', hQ st2.data hcp (fun a h1 h2 => hso2 a fun h => h.elim h1 fun h => h2 (hsc1.mp h)) hch⟩
  · -- the callee's writes: the destination and its scratch
    exact hso2 a fun h => ha (.inr (.inl (h.elim .inr .inl)))
  · rcases h with h | h
    · exact .inl (.inl (hstk (hsc1.mp h).1 (hsc1.mp h).2))
    · exact .inl (.inr ((inRange_iff hnwO).mpr (hdO h)))
  · -- the callee's footprint misses `A`'s regions
    obtain ⟨kd, hko, hks, hin⟩ := hAk j b len' hb
    have hb' := hin.2.2 t ht
    rcases h with h | h
    · have := hsc1.mp h
      exact kb_disj hpre.1 (labs_ok hpre) (by omega) hks hb' ⟨by omega, by omega, by omega, by omega⟩
    · exact kb_disj hpre.1 (labs_ok hpre) (by omega) hko hb' (out_kb hpre ((inRange_iff hnwO).mpr (hdO h)))
  · rw [hg]
    exact base_aliases hpre (by omega) (by rw [hBr]; rfl) hBal hB' hf' (hal _ hB')
  · rw [hg]
    exact base_bounds hpre hS (by rw [hBr]; rfl) hBbd hB' hf' (fun q hq => by cases hq)
  · intro a h
    rw [hg]
    rcases h with h | h
    · rw [List.append_nil, ← List.append_assoc] at h
      rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)
      · -- the return address: the return slot, below the frame
        obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
        simp only [List.mem_singleton] at hq
        subst hq
        obtain ⟨e1, e2⟩ := base_get hAr (j := 8) (by decide) hb
        rw [show ((baseRs 712).getD 8 (0, 0)).1 = 23 from rfl] at e1
        rw [show ((baseRs 712).getD 8 (0, 0)).2 = 8 from rfl] at e2
        subst e1 e2
        simp only at h1 h2
        exact .inr (.inr (.inl (.inl ((TaskPre.Out_iff hpre.1 (by omega)).mpr ⟨by omega, by omega⟩))))
    · exact .inr (.inl h)

omit [Host] in
/-- **The stage's first `n` elements**, as scalars. -/
theorem stage_es {d : DataMem} {a : BitVec 64} {n : Nat} {val : Nat → E} (h : StageAt d a n val) (hn : n ≤ 128)
    (hnw : NoWrap a (24 * n)) : EsAt d a ((List.range n).map val) := by
  unfold NoWrap at hnw
  suffices ∀ m ≤ n, EsAt d a ((List.range m).map val) from this n le_rfl
  intro m hm
  induction m with
  | zero => exact ProverAsm.Bus.X64.FoldWindow.esAt_nil d a
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hx := h m (by omega)
    simp only [show m < n from by omega, ite_true] at hx
    refine ProverAsm.Bus.X64.FoldWindow.esAt_append (ih (by omega)) (by simpa using hx) ?_
    unfold NoWrap; simp; omega

/-- **The copy loop's two new regions** (17, the destination's 64 bytes, in the task's rows; 18, the
stage's, below the local area's first 712 bytes), both born: fresh. -/
theorem fresh_copy (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {B : Cut2} (hBr : B.rs = baseRs 712 ++ [(107, 64), (108, 64)]) (hBb : 17 ∈ B.born ∧ 18 ∈ B.born)
    {g' : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (hB' : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g' d) (hf' : Fixed m0 48 g')
    (h17 : InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (.out 1) (g' 107) 64)
    (h18 : InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (.stk 48 3120)
      (g' 108) 64) :
    Fresh2 m0 d (OC S (famsOut dst r eq values rows pairs identity identityPairs index) m0) B g' 17 := by
  have hL := labs_ok hpre
  have hreg : ∀ j b n, (B.regions g')[j]? = some (b, n) →
      InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0
        ((ksL 712 ++ ([.out 1, .stk 48 3120] : List Kd)).getD j .frm) b n ∧ 0 < n := fun j b n h => by
    rcases Nat.lt_or_ge j 17 with hj | hj
    · have := base_inK hpre hS hB' hf' (c := B) (loc := 712) (by rw [hBr]; rfl) (by omega) j hj b n h
      rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ksL]; omega),
        ← List.getD_eq_getElem?_getD]
    · rw [Cut.regions_get, hBr] at h
      match j, hj, h with
      | 17, _, h => cases h; exact ⟨h17, by decide⟩
      | 18, _, h => cases h; exact ⟨h18, by decide⟩
      | j + 19, _, h => simp [baseRs] at h
  intro j hj b n hb
  obtain ⟨hin, hpos⟩ := hreg j b n hb
  have hj' : j = 17 ∨ j = 18 := by
    rw [Cut.regions_get, hBr] at hb
    by_contra hc
    rw [List.getElem?_eq_none (by simp [baseRs]; omega)] at hb
    cases hb
  refine ⟨hin.2.1.of_kept hk, hin.1, fun r2 b2 n2 hne h2 _ => ?_, fun hnb => ?_, fun _ i hi => ?_⟩
  · obtain ⟨hin2, hpos2⟩ := hreg r2 b2 n2 h2
    refine kd_apart hpre.1 hL (by omega) ?_ hpos hpos2 hin hin2
    have hr2 : r2 < 19 := by
      rw [Cut.regions_get, hBr] at h2
      by_contra hc
      rw [List.getElem?_eq_none (by simp [baseRs]; omega)] at h2
      cases h2
    rcases hj' with rfl | rfl <;> interval_cases r2 <;> first | exact absurd rfl hne | decide
  · rcases hj' with rfl | rfl
    · exact absurd hBb.1 hnb
    · exact absurd hBb.2 hnb
  · rcases hj' with rfl | rfl
    · refine .inl (.inr ?_)
      have hnw := (hpre.1.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).2.1
      obtain ⟨q, hq, h1, h2⟩ := hin.2.2 i hi
      cases hq
      exact (inRange_iff hnw).mpr ⟨h1, h2⟩
    · exact .inl (.inl ((kb_out hpre.1 hL (by omega) (hin.2.2 i hi)).mpr rfl))

end

end ProverAsm.Bus.X64.Fams
