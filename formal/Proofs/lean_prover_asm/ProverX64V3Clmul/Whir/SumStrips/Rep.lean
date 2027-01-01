module

public import ProverX64V3Clmul.Whir.SumStrips.Enter

/-!
# The sparse transform's second pass: a call of `run_replica`

- `RpAt`: the places of such a call. `repInv`, `repOk`: what it finds. `repCall`: after it, the block `b` holds the model's tile, and nothing else of the claim's
  memory off the stack has changed.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult ev_ptr wordAt_of_bytes)
open ProverX64V3Clmul.Whir.RunReplica (RepAt RepInv RepDone TW tw tileAfter repFix repOwn Cx runReplica_run noOwn)

@[expose] public section

/-- The places of a call: the closure's environment and the strip's word are on the frame at `f`, the tile is the block `b`. -/
def RpAt (A : SumAt) (f : BitVec 64) (b : BitVec 64 × Nat) : RepAt := ⟨A, f + BitVec.ofNat 64 216, f + BitVec.ofNat 64 136, b.1⟩

/-- **After a call**: the block `b` holds the tile, and the rest is as in the memory `d0`. -/
structure Rp (A : SumAt) (D : SumData) (m : MachineData) (S : Nat) (b : BitVec 64 × Nat) (s r : Nat) (g0 : Nat → BitVec 64) (d0 : DataMem) (g : Nat → BitVec 64) (d : DataMem) :
    Prop where
  g : g = g0
  tile : TW (RpAt A (g0 17) b) (tw (tileAfter D s r)) (48 * D.rows) d
  same : ∀ q, ¬ InRange b.1 b.2 q → ¬ scratchRet m S q → d.get? q = d0.get? q

end

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k kr : Nat} {g : Nat → BitVec 64} {st st1 : MachineState} {A' B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop}

/-- A claim's writes in a walk are on its stack or in the limits. -/
theorem sameStk (hok : Ok L.F (CX A D c m S bs d)) (hA : AT A D c m S k bs d A' P g st) (hsA : Shape L [] [] A') {SS : SState}
    (hm : Match (A'.envAt k g st.data) SS st1.data) (hw : writesWithin SS [(0, 0, L.F)] = true) {q : BitVec 64} (hq : ¬ scratch m S q) :
    st1.data.dmem.get? q = st.data.dmem.get? q :=
  hm.sameOutside_within hA.wf hw q fun hl ↦ hq (hok.limF hsA hA.fixed hl)

/-- The bytes that the call reads. -/
theorem repFix_of {b : BitVec 64 × Nat} {f q : BitVec 64} (hf : f.toNat + 376 ≤ 2 ^ 64) (h : repFix (RpAt A f b) D q) :
    (f.toNat + 136 ≤ q.toNat ∧ q.toNat < f.toNat + 376) ∨ Fixs A D q := by
  have e : ∀ o < 376, (f + BitVec.ofNat 64 o).toNat = f.toNat + o := fun o ho ↦ toNat_off (n := 376) (by unfold NoWrap; omega) ho
  rcases h with h | h | h | h
  · have h : InRange (f + BitVec.ofNat 64 216) 64 q := h
    rw [inRange_iff (by rw [e _ (by decide)]; omega), e _ (by decide)] at h
    exact .inl (by omega)
  · have h : InRange (f + BitVec.ofNat 64 136) 8 q := h
    rw [inRange_iff (by rw [e _ (by decide)]; omega), e _ (by decide)] at h
    exact .inl (by omega)
  · exact .inr (.inr ⟨"memcpy", by simp, h⟩)
  · exact .inr (.inl h)

/-- **The call's memory is the claim's.** -/
theorem repOk {b : BitVec 64 × Nat} (hb : b ∈ bs) (hbn : b.2 = 24 * El D) (hok : Ok L.F (CX A D c m S bs d)) (hA : AT A D c m S k bs d A' P g st) {SS : SState}
    (hm : Match (A'.envAt k g st.data) SS st1.data) (r1 : rspOf st1.data = g 17) (hS : 992 ≤ S) (hdf : st1.data.df = false) :
    Ok 624 (Cx (RpAt A (g 17) b) D st1.data (S - 368)) := by
  have hr := hok.rsp
  have hrm : (rspOf (CX A D c m S bs d).m0).toNat = (rspOf m).toNat := rfl
  have hSx : (CX A D c m S bs d).S = S := rfl
  have hfb : (g 17).toNat + 368 = (rspOf m).toNat := hok.fb hA.fixed
  obtain ⟨s1, s2⟩ := callStk hok hA hm r1 (n := S - 368) (by omega)
  have hk1 : ∀ q, (Fixs A D q ∨ Ownb A D c bs q) → (st1.data.dmem.get? q).isSome := fun q hq ↦
    hm.kept_ro hA.wf q (hA.kept q (hq.elim (hok.fixMap q) (hok.ownMap q)))
  have own : ∀ q, repOwn (RpAt A (g 17) b) D q → Ownb A D c bs q := fun q hq ↦ .inr ⟨b, hb, by
    rw [show b.2 = 384 * D.rows by rw [hbn]; show 24 * (D.rows * 16) = _; omega]; exact hq⟩
  have low : ∀ q, scratchRet st1.data (S - 368) q → q.toNat < (g 17).toNat + 8 := fun q hq ↦ by
    unfold scratchRet at hq
    rw [r1, inRange_iff (by rw [ChunkWalk.toNat_sub (by omega)]; omega), ChunkWalk.toNat_sub (by omega)] at hq
    omega
  have hi : ∀ q : BitVec 64, (g 17).toNat + 136 ≤ q.toNat ∧ q.toNat < (g 17).toNat + 376 → scratchRet m S q := fun q hq ↦ (hok.scrR q).2 (by omega)
  refine ⟨s1, show 624 ≤ S - 368 by omega, hdf, fun q hq ↦ ⟨fun hf ↦ ?_, fun ho ↦ (hok.off q (s2 q hq)).2 (own q ho)⟩, fun q hq ho ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ hk1 q (.inr (own q hq))⟩
  · rcases repFix_of (by omega) hf with h | h
    · have := low q hq; omega
    · exact (hok.off q (s2 q hq)).1 h
  · rcases repFix_of (by omega) hq with h | h
    · exact (hok.off q (hi q h)).2 (own q ho)
    · exact hok.apart q h (own q ho)
  · rcases repFix_of (by omega) hq with h | h
    · obtain ⟨o, ho, rfl⟩ := addr_of_range (b := g 17) (n := 376) (a := q) (by omega) (by omega)
      exact hm.kept_ro hA.wf _ (hA.kept _ (hok.frameMap hA.fixed ho))
    · exact hk1 q (.inl h)

/-- **What the call finds.** -/
theorem repInv {b : BitVec 64 × Nat} (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hb : b ∈ bs) (hbn : b.2 = 24 * El D)
    (hA : AT A D c m S k bs d A' P g st) (hsA : Shape L [] [] A') {SS : SState} (hm : Match (A'.envAt k g st.data) SS st1.data) (hw : writesWithin SS [(0, 0, L.F)] = true) {s : Nat}
    (g53 : g 53 = BitVec.ofNat 64 s) (hs : s < 64)
    (hen : envW.all (fun w ↦ (List.range 8).all fun o ↦ findWrite 0 (w.off + o) SS.mem == some (w.v, o) ||
      (w.off + 8 ≤ 368 && A'.words.contains w && (findWrite 0 (w.off + o) SS.mem).isNone)) = true) : RepInv (RpAt A (g 17) b) D s st1.data.dmem := by
  have hok := hcl.ok hsg hcl.mapped
  have hr := hok.rsp
  have hrm : (rspOf (CX A D c m S bs d).m0).toNat = (rspOf m).toNat := rfl
  have hfb : (g 17).toNat + 368 = (rspOf m).toNat := hok.fb hA.fixed
  have hP := hA.p
  have nS : ∀ q, Fixs A D q → ¬ scratch m S q := fun q hq hsc ↦ (hok.off q (LibcWitness.scratch_scratchRet hsc)).1 hq
  have hfix : ∀ q, Fixs A D q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    (sameStk hok hA hsA hm hw (nS q hq)).trans ((hP.fix q hq).trans (hsg.fix q hq))
  have h0 : (A'.envAt k g st.data).regions[0]? = some (g 17, 376) := by
    show (A'.regions g)[0]? = _
    rw [Cut.regions_get, hsA.rs]; rfl
  have hwd : ∀ w ∈ envW, WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 w.off) 8 (w.v.eval (A'.envAt k g st.data)).toNat := fun w hw ↦ by
    have h1 := List.all_eq_true.mp hen w hw
    have hoff : w.off + 8 ≤ 376 ∧ w.r = 0 ∧ w.n = 8 := (by decide : ∀ w ∈ envW, w.off + 8 ≤ 376 ∧ w.r = 0 ∧ w.n = 8) w hw
    refine wordAt_of_bytes fun o ho ↦ ?_
    have h2 := List.all_eq_true.mp h1 o (List.mem_range.mpr ho)
    rw [add_ofNat_add, hm.mem 0 _ _ h0 _ (by omega), memByte]
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · rw [beq_iff_eq.mp h2]
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.contains_iff_mem] at h2
      rw [h2.2]
      have h3 := hA.m.known w h2.1.2 o (by omega)
      rw [hoff.2.1, Env.base_eq (env := A'.envAt k g st.data) h0] at h3
      exact h3
  have con : ∀ j, 18 ≤ j → j < 40 → g j = Gj A D j := fun j h1 h2 ↦ hP.con j h1 h2
  have bs2 : ∀ {i j n : Nat}, L.ro[i]? = some (j, n) → (A'.envAt k g st.data).base (i + 1) = g j := fun {i j n} hi ↦ by
    refine Env.base_eq (n := n) ?_
    show (A'.regions g)[i + 1]? = _
    rw [Cut.regions_get, hsA.rs, List.getElem?_cons_succ, List.append_nil, List.append_nil, hi]; rfl
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have e1 := bs2 (i := 1) (j := 22) (n := 8) rfl
  have e2 := bs2 (i := 2) (j := 23) (n := 8) rfl
  have W := fun w hw ↦ hwd w hw
  refine ⟨hcl.inv.fit, hcl.inv.place, srcAt hcl.inv.fit hcl.inv.place hcl.inv.src fun q hq ↦ hfix q (.inl hq), fun i v hv ↦ ?_, ?_, ?_, ?_, ?_, (hcl.got "memcpy" (by simp)).2, ?_⟩
  · have hf : ∀ n, n + 8 * i + 216 < 2 ^ 64 → (RpAt A (g 17) b).env + BitVec.ofNat 64 (8 * i) = g 17 + BitVec.ofNat 64 (216 + 8 * i) := fun _ _ ↦ add_ofNat_add ..
    have hi : i < 8 := (List.getElem?_eq_some_iff.mp hv).1
    rw [hf 0 (by omega)]
    have V : ∀ w ∈ envW, w.off = 216 + 8 * i → w.v.eval (A'.envAt k g st.data) = v → WordAt st1.data.dmem (g 17 + BitVec.ofNat 64 (216 + 8 * i)) 8 v.toNat := fun w hw ho he ↦ by
      rw [← he, ← ho]; exact W w hw
    match i, hi with
    | 0, _ => exact V ⟨0, 216, 8, .ptr 3 0⟩ (by decide) rfl (((ev_ptr (r := 3) (o := 0)).trans (z _)).trans ((e2.trans (con 23 (by decide) (by decide))).trans (Option.some.inj hv)))
    | 1, _ => exact V ⟨0, 224, 8, .var 24⟩ (by decide) rfl ((con 24 (by decide) (by decide)).trans (Option.some.inj hv))
    | 2, _ => exact V ⟨0, 232, 8, .ptr 2 0⟩ (by decide) rfl (((ev_ptr (r := 2) (o := 0)).trans (z _)).trans ((e1.trans (con 22 (by decide) (by decide))).trans (Option.some.inj hv)))
    | 3, _ => exact V ⟨0, 240, 8, .var 25⟩ (by decide) rfl ((con 25 (by decide) (by decide)).trans (Option.some.inj hv))
    | 4, _ => exact V ⟨0, 248, 8, .var 26⟩ (by decide) rfl ((con 26 (by decide) (by decide)).trans (Option.some.inj hv))
    | 5, _ => exact V ⟨0, 256, 8, .ptr 0 136⟩ (by decide) rfl ((ev_ptr (r := 0) (o := 136)).trans (by rw [Env.base_eq (env := A'.envAt k g st.data) h0]; exact Option.some.inj hv))
    | 6, _ => exact V ⟨0, 264, 8, .var 27⟩ (by decide) rfl ((con 27 (by decide) (by decide)).trans (Option.some.inj hv))
    | 7, _ => exact V ⟨0, 272, 8, .var 28⟩ (by decide) rfl ((con 28 (by decide) (by decide)).trans (Option.some.inj hv))
  · have := W ⟨0, 136, 8, .var 53⟩ (by decide)
    have e : (Sym.var 53).eval (A'.envAt k g st.data) = BitVec.ofNat 64 s := g53
    rw [e, toNat_ofNat_of (by omega)] at this
    exact this
  · refine ((hcl.got "memcpy" (by simp)).1).of_agree fun i hi ↦ hfix _ (.inr ⟨"memcpy", by simp, ?_⟩)
    have hN := (hcl.got "memcpy" (by simp)).2
    rw [inRange_iff hN, toNat_off hN hi]; omega
  · show NoWrap (g 17 + BitVec.ofNat 64 216) 64
    unfold NoWrap; rw [toNat_off (n := 376) (by unfold NoWrap; omega) (by decide)]; omega
  · show NoWrap (g 17 + BitVec.ofNat 64 136) 8
    unfold NoWrap; rw [toNat_off (n := 376) (by unfold NoWrap; omega) (by decide)]; omega
  · have e : 384 * D.rows = b.2 := by rw [hbn]; show _ = 24 * (D.rows * 16); omega
    show NoWrap b.1 (384 * D.rows)
    rw [e]; exact (hsg.blk b hb).1

theorem replica_label (hp : Placed RunReplica.code kr) : Kraken.label! "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11whir_induce32transpose_forward_ntt_sparse_exts1_00B7_" = Host.addrOf kr :=
  hp.label (j := 0) (by decide +kernel)

/-- **A walk to a call of `run_replica`**, and the call, for the replica `n`. -/
theorem repCall (hp : Placed code k) (hpr : Placed RunReplica.code kr) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hS : 992 + rt.budget ≤ S) {b : BitVec 64 × Nat} (hb : b ∈ bs) (hbn : b.2 = 24 * El D)
    (hA : AT A D c m S k bs d A' P g st) (hsA : Shape L [] [] A') (hsB : Shape L [] [] B) (hri : A'.ret = B.i) {j n s : Nat} {r : Sym} (hrun : walkOf A' (okRep A' B j r) = true)
    (hal : B.aliases = []) (hbd : B.bounds = []) (hj : g j = b.1) (hrn : r.eval (A'.envAt k g st.data) = BitVec.ofNat 64 n) (hn : n < 2 ^ D.R)
    (g53 : g 53 = BitVec.ofNat 64 s) (hs : s < 64) :
    Eventually (Tr rt A D c ids tb m S bs) (fun st2 ↦ AT A D c m S k bs d B (Rp A D m S b s n g st.data.dmem) g st2) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  have hrr := hok.rsp
  have hrm : (rspOf (CX A D c m S bs d).m0).toNat = (rspOf m).toNat := rfl
  have hSx : (CX A D c m S bs d).S = S := rfl
  have hfb : (g 17).toNat + 368 = (rspOf m).toNat := hok.fb hA.fixed
  refine walkAt (step_lift (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))) hp hok hC hsA hA (by simp) noOwn hrun (fun lf hk ↦ ?_) fun lf st1 hk hm _ hpc ↦ ?_
  · unfold okRep at hk
    split at hk
    · rename_i l i' hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hs, hk.1.1.1.1.1.1.1.2]
      exact congrArg (fun r ↦ (Host.addrOf (k + r)).toBitVec) hri
    · cases hk
  unfold okRep at hk
  split at hk
  swap
  · cases hk
  rename_i l i' hs'
  rw [hs'] at hpc
  obtain ⟨hpc1, hret⟩ := hpc
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hco⟩, hrsp⟩, hrdi⟩, hrsi⟩, hrdx⟩, hrcx⟩, hen⟩ := hk
  have h0 : (A'.envAt k g st.data).regions[0]? = some (g 17, 376) := by
    show (A'.regions g)[0]? = _
    rw [Cut.regions_get, hsA.rs]; rfl
  have r1 : rspOf st1.data = g 17 := by
    refine (hm.regs .rsp _ hrsp).trans ((ev_ptr (env := A'.envAt k g st.data) (r := 0) (o := 0)).trans ?_)
    rw [Env.base_eq (env := A'.envAt k g st.data) h0]
    exact BitVec.add_zero _
  have hlim : writesWithin lf.S [(0, 0, L.F)] = true := by
    have h := hco
    simp only [FnWalk.callOk, callOk2, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.2
  have hO := repOk hb hbn hok hA hm r1 (by omega) (hm.df.trans hA.p.df)
  have hI := repInv hcl hsg hb hbn hA hsA hm hlim g53 hs (by simpa only [Bool.and_assoc] using hen)
  obtain ⟨-, s2⟩ := callStk hok hA hm r1 (n := S - 368) (by omega)
  have own : ∀ q, repOwn (RpAt A (g 17) b) D q ↔ InRange b.1 b.2 q := fun q ↦ by
    have e : 384 * D.rows = b.2 := by rw [hbn]; show _ = 24 * (D.rows * 16); omega
    show InRange b.1 (384 * D.rows) q ↔ _
    rw [e]
  have hi : ∀ q : BitVec 64, (g 17).toNat + 136 ≤ q.toNat ∧ q.toNat < (g 17).toNat + 376 → scratchRet m S q := fun q hq ↦ (hok.scrR q).2 (by omega)
  have hRd : ∀ q, (Cx (RpAt A (g 17) b) D st1.data (S - 368)).Rd q → AllocRd S (RS A D c ids tb) (sumW A D c) m bs q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · rcases repFix_of (by omega) hq with h | h
      · exact .inr (.inr (.inl (hi q h)))
      · exact sub_rd (d := d) (.inl h)
    · exact sub_rd (d := d) (.inr (.inl (.inr ⟨b, hb, (own q).1 hq⟩)))
    · exact .inr (.inr (.inl (s2 q hq)))
  have hWr : ∀ q, (Cx (RpAt A (g 17) b) D st1.data (S - 368)).Wr q → AllocWr S (sumW A D c) m bs q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact sub_wr (d := d) (.inl (.inr ⟨b, hb, (own q).1 hq⟩))
    · exact sub_wr (d := d) (.inr (s2 q hq))
  have e0 : st1 = ⟨st1.data, Host.addrOf kr⟩ := by
    rw [← replica_label hpr, ← hpc1]
  rw [e0]
  have h16 := hcl.h16
  refine Eventually.monoR (runReplica_run (R := RpAt A (g 17) b) (D := D) (c := s) (rep := n) hpr (step_lift hRd hWr) (call_lift hRd hWr) (by omega) hO (by rw [r1]; omega) hI hs hn
    ((hm.regs .rdi _ hrdi).trans ((ev_ptr (env := A'.envAt k g st.data) (r := 0) (o := 216)).trans (by rw [Env.base_eq (env := A'.envAt k g st.data) h0]; rfl)))
    ((hm.regs .rsi _ hrsi).trans hj) ((hm.regs .rdx _ hrdx).trans (nS_at hA)) ((hm.regs .rcx _ hrcx).trans hrn)) fun st2 h2 ↦ ?_
  have low : ∀ q, scratch st1.data (S - 368) q → (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (g 17).toNat := fun q hq ↦ by
    unfold scratch at hq
    rw [r1, inRange_iff (by rw [ChunkWalk.toNat_sub (by omega)]; omega), ChunkWalk.toNat_sub (by omega)] at hq
    omega
  have hg : gC [] [] [] (A'.envAt k g st.data) st2.data = g := funext fun _ ↦ rfl
  have hM : Rp A D m S b s n g st.data.dmem g st2.data.dmem := ⟨rfl, h2.tile, fun q h3 h4 ↦
    (h2.same q (fun h ↦ h3 ((own q).1 h)) fun h ↦ h4 ((hok.scrR q).2 (by have := low q h; omega))).trans
      (sameStk hok hA hsA hm hlim fun h ↦ h4 (LibcWitness.scratch_scratchRet h))⟩
  have := callL (M := Rp A D m S b s n g st.data.dmem) (st2 := st2) hok hC hA hsA hsB (by simp) hm hco (h2.pc.trans hret) h2.rsp h2.df h2.saved h2.kept
    (fun q h3 h4 ↦ h2.same q (fun h ↦ h3 (.inr ⟨b, hb, (own q).1 h⟩)) fun h ↦ h4 (low q h)) hal hbd fun _ ↦ by rw [hg]; exact hM
  rw [hg] at this
  exact this

end

end

end ProverX64V3Clmul.Whir.SumStrips
