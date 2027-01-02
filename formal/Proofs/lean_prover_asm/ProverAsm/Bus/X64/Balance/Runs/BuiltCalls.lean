module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltRo
public import ProverAsm.Bus.X64.Balance.Runs.GrpCalls
public import ProverAsm.Bus.X64.LeafFns.Contract
public import ProverAsm.Bus.X64.Balance.Build.CoordL
import ProverAsm.Bus.X64.Balance.Kept
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.RtFrame
import ProverAsm.Heavy

/-!
# The calls of the blocks' loops of `leaf::prove_balance`

- `Body.memcpyTo`: a call of `memcpy` into a part of a held block, from any region that a callee can read.
- `Body.swapVec`: the body after a call that writes the ranges `L` of the frame and puts a `Vec`'s buffer in the place of another.
- `Body.pushTerms`: a call of `push_terms` for the terms at `1392` and the constant at `2080`.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Rows
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Bus.X64.LeafFns (PushTermsAbort PushTermsFit)
open LeanVM.Parameters (E)

public section

section
variable [Host] {k : Nat} {c : Call} {σ' σ'' : RtState} {lines : Nat → BitVec 64 × Nat} {own R' : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {Sr n : Nat} {m m' : MachineData}

/-- **A call of `memcpy`**: the `n` bytes of `y` go to offset `o` of the held block `x`. -/
theorem Body.memcpyTo {o : Nat} {x y : BitVec 64 × Nat} (hcpy : MemcpySpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines own 8 st.data) (hS : Sr + 2464 ≤ c.S) (hpc : st.pc = Kraken.label! "memcpy") (hx : x ∈ own) (f2 : Fit σ' st.data Sr y) (hd : ∀ q, InRange y.1 y.2 q → ¬ InRange (off x.1 o) n q)
    (hdi : reg st.data .rdi = off x.1 o) (hsi : reg st.data .rsi = y.1) (hdx : (reg st.data .rdx).toNat = n) (h0 : 0 < n) (hn : o + n ≤ x.2) (hn' : y.2 = n) (hs : Reaches s0 st)
    (cont : ∀ st2, st2.pc = retOf st.data → Body c σ' lines own 0 st2.data → (∀ keep : List (BitVec 64 × Nat), (∀ b' ∈ keep, b' ∈ own ∧ b' ≠ x) → Stay c [] ((balancePs c.m0, 288) :: keep) st.data st2.data) → (∀ i, i < x.2 → (i < o ∨ o + n ≤ i) → st2.data.dmem.get? (x.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (x.1 + BitVec.ofNat 64 i)) → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      Moved st.data.dmem st2.data.dmem y.1 (off x.1 o) n → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  have hP : PartOf own (off x.1 o, n) := ⟨h0, x, hx, o, rfl, hn⟩
  have f1 := hb.seen_part (n := Sr) hE hS hx h0 hn
  rw [show y = (y.1, n) from Prod.ext rfl hn'] at f2 hd
  have a1 := hk.rtPre H (by decide) hS
  have a0 := hk.rtPre H (Sr := 0) (by decide) (by omega)
  have sub : ∀ {q : BitVec 64}, InRange (off x.1 o) n q → InRange x.1 x.2 q := fun {q} hq ↦ by
    obtain ⟨b, hb', -, -, -, hs⟩ := hP.sub fun b hb' ↦ (own_live hk hb').2.1
    have hw := (own_live hk hx).2.1
    have hw' := hw
    unfold NoWrap at hw'
    have e : (off x.1 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    have := (NativeRustcX64.Sym.inRange_iff (by show _ + _ ≤ 2 ^ 64; omega)).mp hq
    exact (NativeRustcX64.Sym.inRange_iff hw).mpr (by omega)
  have noStk : ∀ q, InRange (off x.1 o) n q → ¬ scratchRet st.data Sr q := fun q hq hx' ↦ hk.own_stk H hx (sub hq) (stk_ret H (hk.callee_ret H (by decide) hS hx'))
  have hpre : MemcpyPre st.data := by
    refine ⟨a0.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hdi, hsi, hdx]
    · exact f1.map
    · exact f2.map
    · exact f1.off.1
    · exact f2.off.1
    · exact f1.apart f2 fun q hq hq' ↦ hd q hq' hq
    · have f0 := hb.seen_part (n := 0) hE (by omega) hx h0 hn
      have := f0.off.2
      rw [Nat.zero_add, show rspOf st.data - BitVec.ofNat 64 0 = rspOf st.data from BitVec.sub_zero _] at this
      exact this
  refine lib_step hcpy hpc ⟨hpre, a1.1, DataRule.of_rt (hk.rule H (by decide) (by omega)) a1 (by rw [hdi, hdx]; exact f1.own)⟩ hs fun st2 p1 p2 ⟨p3, p4⟩ _ p5 ↦ ?_
  obtain ⟨hk2, hby⟩ := rtBack_memcpy (l := NativeRustcX64.bytesOf st.data.dmem y.1 n) a1 p3 p4 (by rw [hdi, hdx]; exact fun i hi ↦ ⟨f1.map i hi, f1.own _ (inRange_lt' hi)⟩) (by rw [hdi, hdx]; exact f1.off.1) (by rw [hdi, hdx]; exact f1.got)
    (by rw [hdx]; simp [NativeRustcX64.bytesOf]) (by rw [hsi]; exact bytesOf_at f2.map) (by
      rw [hdi, show (NativeRustcX64.bytesOf st.data.dmem y.1 n).length = n by simp [NativeRustcX64.bytesOf]]
      exact fun i hi hq ↦ noStk _ (inRange_lt' hi) (Nat.lt_of_lt_of_le hq (by omega)))
  rw [hdi] at hby
  rw [hdi, hdx] at hk2
  have hsp' : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [p2, hk.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  have hmine : ∀ q, InRange (off x.1 o) n q → Mine c.S (balancePs c.m0) own c.m0 q := fun q hq ↦ .inr (.inr ⟨x, hx, sub hq⟩)
  refine cont st2 p1 (hb.rtCall (old := []) (new := []) hE (Sr := Sr) (by omega) hk2.post hk2.hole hsp' hk2.df (fun b ↦ by simp) (fun _ hb ↦ absurd hb List.not_mem_nil) hmine (fun q hq ho ↦ absurd ho (f1.own q hq)) (fun _ h ↦ h.elim)
    (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup hk)) (fun keep hkeep ↦ ⟨?_, ?_⟩) ?_ hk2.post.1.1 (moved_bytesOf hby f2.map) p5
  · refine frSame_rt (L := []) H hE.args hk (by omega) hk2.post fun o ho hq ↦ ?_
    have hst := (slot_cases H hE.args (F := 2456) (by omega) ho).1
    exact ((hk.own_src hx (sub hq)).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩).elim
  · exact ownSame_cons (ps_same_rt H hk (by decide) (by omega) hk2.post fun q hq hx' ↦ hk.own_ps H hx (sub hx') hq) (ownSame_rt H hk (by decide) (by omega) hk2.post (fun b hb ↦ (hkeep b hb).1) fun b hb q hq hx' ↦
      (hkeep b hb).2 (own_eq hk (hkeep b hb).1 hx hq (sub hx')))
  · intro i hi hio
    have hl := own_live hk hx
    refine hk.own_keep_rt H (by decide) (by omega) hk2.post hx (inRange_lt' hi) fun hq ↦ ?_
    have hw := hl.2.1
    unfold NoWrap at hw
    have e : (off x.1 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    have h1 := (NativeRustcX64.Sym.inRange_iff (by show _ + _ ≤ 2 ^ 64; omega)).mp hq
    have h2 : (x.1 + BitVec.ofNat 64 i).toNat = x.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    omega

/-- The address is in one of the ranges `L` of the frame. -/
@[expose] def InFr (c : Call) (L : List (Nat × Nat)) (q : BitVec 64) : Prop := ∃ r ∈ L, InRange (bf c.m0 r.1) (r.2 - r.1) q

omit [Host] in
/-- **The body after a call** that writes the ranges `L` of the frame and has the buffer `tb'` of a `Vec` in the place of `tb`. -/
theorem Body.swapVec [Kraken.Labels] {size : Nat} {tb tb' : BitVec 64 × Nat} {L : List (Nat × Nat)} (hE : AtEntry c) (hb : Body c σ' lines (vb size tb ++ R') 8 m) (hS : Sr + 2464 ≤ c.S) (hL : ∀ r ∈ L, r.1 < r.2 ∧ r.2 ≤ 2408)
    (hr : RtPostRel c.rt Sr σ' σ'' (fun q ↦ InFr c L q ∨ InRegions (vb size tb) q) (InRegions (vb size tb)) m m') (hh : HoleKept m m') (hdf : m'.df = false) (hl : σ''.live.Perm (vb size tb' ++ (vb size tb).foldl List.erase σ'.live))
    (hmv : ProverAsm.Statement.TranscriptTier.Moved Sr σ' σ'' m m' (vb size tb) (vb size tb')) (hno : ∀ q, InFr c L q → ¬ σ''.own q) (hsp : rspOf m' = rspOf m + 8#64) :
    Body c σ'' lines (vb size tb' ++ R') 0 m' ∧ Stay c L ((balancePs c.m0, 288) :: R') m m' := by
  have H := hE.home
  have hA := hE.args
  have hSr : Sr + (2456 + 8) ≤ c.S := hS
  have hk := hb.call
  have hSr : Sr + (2456 + 8) ≤ c.S := hS
  have hnd := ProverAsm.Whir.Open.own_nodup hk
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hnd
  have hin : ∀ b ∈ vb size tb, b ∈ vb size tb ++ R' := fun b hb ↦ List.mem_append_left _ hb
  have hfr : ∀ q, InFr c L q → scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q := fun q ⟨r, hr', hq⟩ ↦ mine_frame (o := r.1) (n := r.2 - r.1) hE (by omega) (by have := hL r hr'; omega) hq
  have hG : ∀ q, (InFr c L q ∨ InRegions (vb size tb) q) → Mine c.S (balancePs c.m0) (vb size tb ++ R') c.m0 q := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩
    · exact .inl (hfr q hq)
    · exact .inr (.inr ⟨b, hin b hb, hq⟩)
  have hnew : ∀ b ∈ vb size tb', b ∈ vb size tb ∨ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (vb size tb) q := fun b hb ↦ hmv.elim (fun he ↦ .inl (he ▸ hb)) fun hx ↦ .inr fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := exists_off hq
    exact ((hx b hb).2.2 i hi).1
  have fresh : ∀ b ∈ vb size tb', b ∉ R' := fun b hb hb' ↦ by
    have ho := List.mem_append_right (vb size tb) hb'
    rcases hnew b hb with hx | hx
    · exact n3 b hx b hb' rfl
    · have hlv := own_live hk ho
      have hq : InRange b.1 b.2 b.1 := by unfold InRange; rw [BitVec.sub_self]; exact hlv.2.2.2.2.1
      rcases hx b.1 hq with hx | hx | ⟨b', hb'', hq'⟩
      · exact hk.own_rt ho hq (.inl hx)
      · exact hk.own_rt ho hq (.inr (.inl hx))
      · have e := own_eq hk ho (hin b' hb'') hq hq'
        exact n3 b' hb'' b' (e ▸ hb') rfl
  have one : ∀ k : BitVec 64 × Nat, (vb size k).Nodup := fun k ↦ by
    unfold vb
    split
    · exact List.nodup_nil
    · exact List.nodup_singleton _
  -- The live blocks.
  classical
  let extra := (vb size tb).filter fun b ↦ b ∈ σ''.live
  have hlive : LiveSwap σ' σ'' (vb size tb) (vb size tb' ++ extra) := fun b ↦ by
    have hmem : b ∈ σ''.live ↔ b ∈ vb size tb' ∨ b ∈ (vb size tb).foldl List.erase σ'.live := by rw [hl.mem_iff, List.mem_append]
    by_cases he : b ∈ vb size tb
    · simp only [he, not_true_eq_false, and_false, false_or, List.mem_append, extra, List.mem_filter, true_and, decide_eq_true_eq]
      exact ⟨.inr, fun hx ↦ hx.elim (fun hx ↦ hmem.mpr (.inl hx)) id⟩
    · have hx : b ∈ (vb size tb).foldl List.erase σ'.live ↔ b ∈ σ'.live := by
        revert he
        unfold vb
        split
        · exact fun _ ↦ Iff.rfl
        · intro he
          simp only [List.foldl_cons, List.foldl_nil]
          exact List.mem_erase_of_ne fun e ↦ he (e ▸ List.mem_singleton_self _)
      rw [hmem, hx]
      simp only [List.mem_append, extra, List.mem_filter, he, not_false_eq_true, and_true, false_and, or_false]
      exact or_comm
  have hsp' : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [hsp, hk.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  refine ⟨hb.rtCall hE hSr hr hh hsp' hdf hlive (fun b hb ↦ .inl (hin b hb)) hG (fun q hq ho ↦ ?_) (fun q hq ↦ hq) (fun b hb ↦ ?_) (fun b hb ↦ ?_) (nodup_new (one tb') n2 fresh), ⟨frSame_rt H hA hk hSr hr fun o' ho' hq ↦ ?_, ?_⟩⟩
  · rcases hq with hq | hq
    · exact absurd ho (hno q hq)
    · exact hq
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hnew b hb).imp_left (hin b)
    · exact .inl (hin b (List.mem_filter.mp hb).1)
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inr (List.mem_append_left _ hb)
    · exact .inl ⟨List.mem_append_right _ hb, fun hx ↦ n3 b hx b hb rfl⟩
  · have hst := (slot_cases H hA (F := 2456) (by omega) ho').1
    rcases hq with hq | ⟨b, hb, hq⟩
    · have hn := H.slot_nat hA.wrap (F := 2456) (by omega) ho'
      obtain ⟨r, hr', hq⟩ := hq
      have hr2 := hL r hr'
      have := bf_range (o := r.1) (n := r.2 - r.1) hE (by omega) (by omega) hq
      exact ⟨r, hr', by omega⟩
    · exact ((hk.own_src (hin b hb) hq).elim hst.1 fun ⟨r, hr, hx⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hx⟩).elim
  · have hps : ∀ q, InRange (balancePs c.m0) 288 q → ¬ (InFr c L q ∨ InRegions (vb size tb) q) := fun q hq hx ↦ by
      rcases hx with hx | ⟨b, hb, hx⟩
      · exact H.stk_blocks (stk_ret H (hfr q hx).1) ⟨_, List.mem_cons_self, hq⟩
      · exact hk.own_ps H (hin b hb) hx hq
    refine ownSame_cons (ps_same_rt H hk (by omega) hSr hr hps) (ownSame_rt H hk (by omega) hSr hr (fun b hb ↦ List.mem_append_right _ hb) fun b hb q hq hq' ↦ ?_)
    have ho := List.mem_append_right (vb size tb) hb
    rcases hq' with hq' | ⟨b', hb', hq'⟩
    · exact hk.own_stk H ho hq (stk_ret H (hfr q hq').1)
    · have e := own_eq hk ho (hin b' hb') hq hq'
      exact n3 b' hb' b' (e ▸ hb) rfl

/-- **A call of `push_terms`** for the coordinate `co` at RDI, the terms `ts` in the `Vec` at `1392`, its buffer `tb`, and the constant `x` at `2080`; the weight `w` is at `272`. It returns, the terms in the buffer `tb'`, or an
allocation is refused. -/
theorem Body.pushTerms {co : ProverAsm.Model.Bus.Leaves.Coord} {w x : E} {ts : Array ProverAsm.Model.Bus.Leaves.Term} {tb : BitVec 64 × Nat} {pub : Nat} (hj : ∃ calls, leafJobAllocs calls) (hl : pushTermsLabel ∈ balanceCallees) (hT : PushTermsAbort c.rt Sr)
    (hE : AtEntry c) (hb : Body c σ' lines (vb 48 tb ++ R') 8 st.data) (hS : Sr + 2576 ≤ c.S) (hh : co.height ≤ 1) (hpc : st.pc = Kraken.label! pushTermsLabel)
    (hco : ∀ d, c.a.InputsAt c.m0 d → TCoordAt d (reg st.data .rdi) co) (hw : NoWrap (reg st.data .rdi) 32) (hsi : reg st.data .rsi = bf c.m0 272) (hdx : (reg st.data .rdx).toNat = pub) (hcx : reg st.data .rcx = bf c.m0 1392)
    (hr8 : reg st.data .r8 = bf c.m0 2080) (ew : BytesAt st.data.dmem (bf c.m0 272) w.toBytes) (ex : BytesAt st.data.dmem (bf c.m0 2080) x.toBytes) (hpub : ∀ s ∈ co.publics, pub + s < 2 ^ 64) (hts : TermsAt st.data.dmem (bf c.m0 1392) tb.1 ts)
    (hcap : UsizeAt st.data.dmem (bf c.m0 1392) tb.2) (hfit : PushTermsFit co ts) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ σ'' (tb' : BitVec 64 × Nat) st2, st2.pc = retOf st.data → Body c σ'' lines (vb 48 tb' ++ R') 0 st2.data → Stay c [(1392, 1416), (2080, 2104)] ((balancePs c.m0, 288) :: R') st.data st2.data →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → TermsAt st2.data.dmem (bf c.m0 1392) tb'.1 (ProverAsm.Model.Bus.Leaves.pushTerms pub w co (ts, x)).1 → UsizeAt st2.data.dmem (bf c.m0 1392) tb'.2 →
      BytesAt st2.data.dmem (bf c.m0 2080) (ProverAsm.Model.Bus.Leaves.pushTerms pub w co (ts, x)).2.toBytes → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  have hS' : Sr + 112 * co.height + 2464 ≤ c.S := by omega
  obtain ⟨f1, d1⟩ := hb.seen_frame (n := Sr + 112 * co.height) hE hS' (o := 1392) (k := 24) (by decide) (by decide)
  obtain ⟨f2, d2⟩ := hb.seen_frame (n := Sr + 112 * co.height) hE hS' (o := 272) (k := 24) (by decide) (by decide)
  obtain ⟨f3, d3⟩ := hb.seen_frame (n := Sr + 112 * co.height) hE hS' (o := 2080) (k := 24) (by decide) (by decide)
  have hin : ∀ b ∈ vb 48 tb, b ∈ vb 48 tb ++ R' := fun b hb ↦ List.mem_append_left _ hb
  have fb : ∀ b ∈ vb 48 tb, Fit σ' st.data (Sr + 112 * co.height) b := fun b hx ↦ hb.seen_own hE hS' (hin b hx) (own_live hk (hin b hx)).2.2.2.2.1 (Nat.le_refl _)
  have fr2 : ∀ {o o' : Nat}, o + 24 ≤ 2408 → o' + 24 ≤ 2408 → (o + 24 ≤ o' ∨ o' + 24 ≤ o) → ∀ q, InRange (bf c.m0 o) 24 q → ¬ InRange (bf c.m0 o') 24 q := fun h1 h2 h3 q hq hq' ↦ by
    have e1 := bf_range hE (by omega) (by omega) hq
    have e2 := bf_range hE (by omega) (by omega) hq'
    omega
  obtain ⟨j1, j2⟩ := hb.pushJt hE (by omega)
  obtain ⟨t1, t2⟩ := hb.con hE (by omega) pushTermsTable_mem (by decide)
  have fj := j1.fit hE hb hS'
  have ft := t1.fit hE hb hS'
  have ha := hE.call.inputs.apart
  have hmem : ∀ b ∈ [(bf c.m0 1392, 24), (bf c.m0 272, 24), (bf c.m0 2080, 24)] ++ vb 48 tb, Fit σ' st.data (Sr + 112 * co.height) b := fun b hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact f1
      · exact f2
      · exact f3
    · exact fb b hx
  have hro : ∀ t ∈ pushTermsRodata, RoSeen c σ' (vb 48 tb ++ R') st.data t := fun t ht ↦ by
    simp only [pushTermsRodata, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact t1
    · exact j1
  have frStk : ∀ {o : Nat}, o + 24 ≤ 2408 → ∀ q, InRange (bf c.m0 o) 24 q → scratchRet c.m0 c.S q := fun h q hq ↦ stk_ret H (mine_frame hE (by omega) h hq).1
  have hroAp : ∀ t ∈ pushTermsRodata, ∀ b ∈ [(bf c.m0 1392, 24), (bf c.m0 272, 24), (bf c.m0 2080, 24)] ++ vb 48 tb, Apart t.1 t.2 b.1 b.2 := fun t ht b hx ↦ by
    have h1 := hro t ht
    refine (h1.fit hE hb hS').apart (hmem b hx) fun q hq hq' ↦ ?_
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact h1.seen.stack q hq (frStk (by decide) q hq')
    · exact h1.held q hq ⟨b, hin b hx, hq'⟩
  have hpre : PushTermsPre c.rt Sr σ' co w pub ts x tb.1 tb.2 c.a.inputs st.data ∧ PushTermsFit co ts := by
    unfold PushTermsPre
    simp only [hsi, hcx, hr8]
    refine ⟨⟨hk.rule H (by decide) (by omega), hk.rtPre H (by decide) (by omega), hco _ (hE.call.inputs.stable _ fun q hq ↦ hb.inputs hE hq), hw, fun d hd ↦ hco d (hE.call.inputs.stable _ fun q hq ↦ (hd q hq).trans (hb.inputs hE hq)),
      ew, hdx, hpub, hts, hcap, ?_, ex, t2, j2, ⟨⟨fun b hx ↦ ?_, ?_⟩, fun t ht ↦ ?_, hroAp⟩, fun q hq ↦ ?_⟩, hfit⟩
    · by_cases h0 : tb.2 = 0
      · exact .inl h0
      · exact .inr (hk.own.live _ (hin _ (by rw [vb, ite_eq_right h0]; exact List.mem_singleton_self _)))
    · have f := hmem b hx
      exact ⟨f.off, fun i hi ↦ f.own _ (inRange_lt' hi), f.got⟩
    · refine List.pairwise_cons.mpr ⟨fun b hx ↦ ?_, List.pairwise_cons.mpr ⟨fun b hx ↦ ?_, List.pairwise_cons.mpr ⟨fun b hx ↦ ?_, ?_⟩⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact f1.apart f2 (fr2 (by decide) (by decide) (by decide))
        rcases List.mem_cons.mp hx with rfl | hx
        · exact f1.apart f3 (fr2 (by decide) (by decide) (by decide))
        · exact f1.apart (fb b hx) fun q hq hq' ↦ (d1 q hq).2.1 ⟨b, hin b hx, hq'⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact f2.apart f3 (fr2 (by decide) (by decide) (by decide))
        · exact f2.apart (fb b hx) fun q hq hq' ↦ (d2 q hq).2.1 ⟨b, hin b hx, hq'⟩
      · exact f3.apart (fb b hx) fun q hq hq' ↦ (d3 q hq).2.1 ⟨b, hin b hx, hq'⟩
      · unfold bufBlock
        split
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
    · have f := (hro t ht).fit hE hb hS'
      exact ⟨f.off, fun i hi ↦ f.own _ (inRange_lt' hi), f.got⟩
    · have hi := inputs_ro hE (r := (q, 1)) Nat.zero_lt_one (by have := q.isLt; unfold NoWrap; omega) fun q' hq' ↦ by
        obtain ⟨i, hi, rfl⟩ := exists_off hq'
        obtain rfl : i = 0 := by omega
        rw [show q + BitVec.ofNat 64 0 = q from BitVec.add_zero _]
        exact hq
      have s := hb.roSeen hE (by omega) hi.1 (List.mem_singleton_self _) Nat.zero_lt_one hi.2
      have hq0 : InRange q 1 q := inRange_self Nat.zero_lt_one
      have hst := s.seen.stack q hq0
      refine ⟨s.rt q hq0, fun hx ↦ hst (stk_ret H (hk.callee_ret H (by omega) (by omega) hx)), fun hx ↦ hst (frStk (by decide) q hx), fun hx ↦ hst (frStk (by decide) q hx), fun hx ↦ ?_⟩
      by_cases h0 : tb.2 = 0
      · rw [h0] at hx
        exact absurd hx (Nat.not_lt_zero _)
      · exact s.held q hq0 ⟨(tb.1, 48 * tb.2), hin _ (by rw [vb, ite_eq_right h0]; exact List.mem_singleton_self _), hx⟩
  have hrun := hT σ' co w pub ts x tb.1 tb.2 c.a.inputs st.data hpre
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st2 ⟨hx, hs2⟩ ↦ ?_
  rcases hx with ⟨p1, p2, p3, p4⟩ | p3
  · obtain ⟨σ'', tp', cap', q1, q2, q3, -, q4, q5, q6, q7, q8⟩ := p3
    rw [hcx, hr8] at q5
    rw [hcx] at q6 q7
    rw [hr8] at q8
    have eG : ∀ q, (InRange (reg st.data .rcx) 24 q ∨ InRange (reg st.data .r8) 24 q ∨ InRegions (bufBlock tb.1 48 tb.2) q) ↔ (InFr c [(1392, 1416), (2080, 2104)] q ∨ InRegions (vb 48 tb) q) := fun q ↦ by
      rw [hcx, hr8]
      simp only [InFr, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]
      exact Iff.rfl
    have q1' : RtPostRel c.rt (Sr + 112 * co.height) σ' σ'' (fun q ↦ InFr c [(1392, 1416), (2080, 2104)] q ∨ InRegions (vb 48 tb) q) (InRegions (vb 48 tb)) st.data st2.data := by
      rw [← funext fun q ↦ propext (eG q)]
      exact q1
    have hB := hb.swapVec (tb' := (tp', cap')) hE hS' (by decide) q1' p4 q2 q3 q4 (fun q ⟨r, hr, hq⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact q5 q ⟨_, List.mem_cons_self, hq⟩
      · exact q5 q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩) p2
    exact cont σ'' (tp', cap') st2 p1 hB.1 hB.2 q1.1.1 q6 q7 q8 (hs.trans hs2)
  · exact .done _ (hR st2 (refused_sub hj hl hs hpc hs2 p3))

#guard_axioms Body.memcpyTo
#guard_axioms Body.pushTerms

end

end

end ProverAsm.Bus.X64.Balance.CutState
