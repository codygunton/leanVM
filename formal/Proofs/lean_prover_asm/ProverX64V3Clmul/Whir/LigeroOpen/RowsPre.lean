module

public import ProverX64V3Clmul.Whir.LigeroOpen.Home
public import ProverAsm.Runtime.X64.HeapTrack
public import ProverAsm.Commit.X64.Rows.Pre
import ProverAsm.Whir.Rec.Kit.Step
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.OpenLater.Pre
import ProverAsm.Commit.X64.Rows.L0Call
import ProverAsm.Commit.X64.Rows.L0Groups
import ProverAsm.Commit.X64.Keep.Hold
import ProverAsm.Commit.X64.Keep.JStep
import ProverAsm.Commit.X64.Keep.Post
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the precondition of `AdditiveNttF64::rows`

- `kept_of`: what the kit keeps at a state that the allocator's calls led to, with one block.
- `rows_pre`: `RowsPre` and `RowsMore` at the call. The caller's regions are as at the entry; the result, the count of the positions and the positions are `open`'s own: two places in its frame, and its block.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Commit.X64.Rows (RowsMore RowsByte wordOf_usize codewordBuf_agree codewordAt_agree nttAt_unique rowsRo)
open ProverX64V3Clmul.Whir.Open
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover

set_option Elab.async false
set_option linter.unusedVariables false

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell ps : BitVec 64} {sc : Scratches} {m m1 : MachineData} {St : BitVec 64 → Prop} {b : BitVec 64 × Nat} {f : Nat}

/-- **What the kit keeps after calls of the allocator**, with one new block. -/
theorem kept_of (H : Home rt S σ T pool wp tb cell sc [] ps m) (hh : Heap rt σ m St [] [b] [] σ1 m1) (hSt : ∀ q, St q → scratchRet m S q)
    (hout : SameOutside m.dmem m1.dmem fun q ↦ σ.own q ∨ scratch m S q ∨ (m.dmem.get? q).isNone) (hsp : rspOf m1 = rspOf m - BitVec.ofNat 64 f) (hdf : m1.df = false)
    (hsv : Saved (pushed m) m m1.dmem) (hret : retOf {m1 with regs := m.regs} = retOf m) : CallKept rt S σ T pool wp tb cell sc f [] ps m σ1 sc.lines [b] m1 := by
  have nb : ∀ {q}, ¬ RtMem σ T sc.lines m.dmem q → ¬ HeapBase σ m [] q := fun hn hb ↦ hb.elim (fun hx ↦ hn (.inl hx)) fun hb ↦ hb.elim (fun hx ↦ hn (.inr (.inl hx))) fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
  have rb : ∀ {q}, HeapBase σ m [] q → RtMem σ T sc.lines m.dmem q := fun hb ↦ hb.elim .inl fun hb ↦ hb.elim (fun hx ↦ .inr (.inl hx)) fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
  have hlb : b ∈ σ1.live := hh.mem_live (List.mem_singleton_self _)
  have hnl : b ∉ σ.live := fun hx ↦ hh.fresh b (List.mem_singleton_self _) ⟨hx, List.not_mem_nil⟩
  have pb : ∀ {q}, ProverAsm.Whir.Rec.Kit.PoolByte σ T pool wp cell sc m q → m1.dmem.get? q = m.dmem.get? q := fun hq ↦
    have P := H.poolByte hq
    hh.mem (nb P.2.1) fun hx ↦ P.1 (hSt _ hx)
  have no : ∀ {q}, ¬ InRegions ([] : List (BitVec 64 × Nat)) q := fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
  have hm := hh.rtAt.2.1.2.2 b hlb
  have tk : ¬ St (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ H.taskOff.1 (hSt _ hx)
  refine
    { rsp := hsp, df := hdf, saved := hsv, ret := hret
      run := ⟨[], fun _ h ↦ absurd h List.not_mem_nil, DispatchRt.of_swap (new := [b]) hh.rtAt H.ready hh.thr hh.kept (fun q hq _ ↦ pb (hq.elim .inl fun h ↦ .inr (.inr h))) hh.live (fun b hb _ q hq ↦ hh.base b hb q hq)
        hh.own (fun _ _ _ ↦ List.not_mem_nil) (fun _ _ _ _ ↦ no) (fun _ _ ↦ no) (fun _ _ _ ↦ List.not_mem_nil) fun q ⟨i, _, hi, hin⟩ ↦ pb (.inr (.inl (.inl ⟨i, hi, .inr hin⟩))),
        fun q hq hs ↦ hh.kept q (fun hx ↦ hq (.inl (rb (hx.elim .inl fun hx ↦ .inr (.inr hx))))) hs⟩
      inTask := H.task0.of_agree fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hh.mem (nb H.task_rt) tk
      mem := fun q hq ↦ hout q fun hx ↦ hq (.inl (hx.elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ hx.elim .inl fun hx ↦ .inr (.inr (.inl hx))))
      old := fun c hc hl ↦ by obtain rfl := List.mem_singleton.mp hc; exact absurd hl hnl
      offLines := fun c hc hx ↦ by
        obtain rfl := List.mem_singleton.mp hc
        obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
        have hi := List.mem_range.mp hi
        have hp : 0 < (sc.lines i).2 := by
          have h0 := hm.2.2.2.2.1
          rw [← e] at h0
          exact Nat.pos_of_mul_pos_left h0
        exact hnl (e ▸ (H.ready.1.2.2.2.1 i hi).2.1 hp)
      own := ⟨fun c hc ↦ by obtain rfl := List.mem_singleton.mp hc; exact hlb, List.pairwise_singleton _ _, fun c hc ↦ by
        obtain rfl := List.mem_singleton.mp hc
        have h1 := H.rsp
        exact ⟨hm.2.1, Fragment.apart_of_disjoint hm.2.2.2.2.1 (Nat.succ_pos _) hm.2.1 (by unfold NoWrap; rw [H.sub le_rfl]; omega) fun q hq hx ↦ (H.stk_rt hx).2 (rb (hh.base _ (List.mem_singleton_self _) q hq))⟩⟩ }

end

/-- A region that is one of `rs`, or part of the record at `w`. -/
@[expose] def Cal (rs : List (BitVec 64 × Nat)) (w : BitVec 64) (r : BitVec 64 × Nat) : Prop := r ∈ rs ∨ r = (w, 72) ∨ r = (w + BitVec.ofNat 64 72, 48)

section
variable {rs : List (BitVec 64 × Nat)} {w : BitVec 64} {r : BitVec 64 × Nat}

theorem shiftN (hn : NoWrap w 176) : (w + BitVec.ofNat 64 72).toNat = w.toNat + 72 := by
  unfold NoWrap at hn
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Cal.apart (h : Cal rs w r) (hw : (w, 176) ∈ rs) (hn : NoWrap w 176) {b : BitVec 64} {n : Nat} (ha : ∀ r ∈ rs, Apart b n r.1 r.2) : Apart b n r.1 r.2 := by
  rcases h with h | rfl | rfl
  · exact ha r h
  · have := ha _ hw
    unfold Apart at this ⊢; simp only at this ⊢; omega
  · have := ha _ hw
    unfold Apart at this ⊢; simp only at this ⊢; rw [shiftN hn]; omega

theorem Cal.noWrap (h : Cal rs w r) (hw : (w, 176) ∈ rs) (ha : ∀ r ∈ rs, NoWrap r.1 r.2) : NoWrap r.1 r.2 := by
  have hn := ha _ hw
  rcases h with h | rfl | rfl
  · exact ha r h
  · have h1 : w.toNat + 176 ≤ 2 ^ 64 := hn
    show w.toNat + 72 ≤ 2 ^ 64
    omega
  · have h1 : w.toNat + 176 ≤ 2 ^ 64 := hn
    show (w + BitVec.ofNat 64 72).toNat + 48 ≤ 2 ^ 64
    rw [shiftN (w := w) hn]; omega

theorem Cal.byte (h : Cal rs w r) (hw : (w, 176) ∈ rs) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ∃ r' ∈ rs, InRange r'.1 r'.2 q ∧ r'.2 > 0 := by
  rcases h with h | rfl | rfl
  · exact ⟨r, h, hq, Nat.lt_of_le_of_lt (Nat.zero_le _) hq⟩
  · exact ⟨_, hw, Nat.lt_of_lt_of_le hq (by decide : 72 ≤ 176), Nat.succ_pos 175⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    have hi : i < 48 := hi
    exact ⟨_, hw, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by show 72 + i < 176; omega), Nat.succ_pos 175⟩

end

theorem runTables_open {t : Label × List UInt8} (ht : t ∈ runLayersTables) : t ∈ openTables := List.mem_append_left _ ht

theorem runTables_pos : ∀ t ∈ runLayersTables, 0 < t.2.length := by decide +kernel

section
variable [Kraken.Labels]

/-- **At the entry of `rows`**, whose frame starts 656 bytes below the entry's RSP: the positions `ps` in `open`'s block at `pb`, their count on the stack, and the arguments. -/
structure AtRows (rt : Runtime) (S Sr : Nat) (σ σ1 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m m1 : MachineData) (pb : BitVec 64) (pc : Nat) (ps : List Nat) : Prop where
  h : OpenPre rt S σ T pool wp cell sc a m
  hS : 336 ≤ S
  hcxa : CxaThreadAtexitLinked
  hk : CallKept rt (S - 288) σ T pool wp (sc.tbs 0) cell sc 656 [] (kP S m) m σ1 sc.lines [(pb, 8 * pc)] m1
  hSr : Sr + 656 ≤ S - 288
  p0 : 0 < ps.length
  p1 : ps.Pairwise (· ≤ ·)
  p2 : ∀ q ∈ ps, q < 2 ^ a.N
  few : ps.length < 2 ^ 51
  hpc : ps.length ≤ pc
  al : pb.toNat % 8 = 0
  hus : UsizesAt m1.dmem pb ps
  harg : WordAt m1.dmem (rspOf m1 + BitVec.ofNat 64 8) 8 ps.length
  hdi : reg m1 .rdi = rspOf m1 + BitVec.ofNat 64 264
  hsi : reg m1 .rsi = a.w + BitVec.ofNat 64 72
  hdx : reg m1 .rdx = a.w
  hcx : reg m1 .rcx = 8#64
  hr8 : reg m1 .r8 = 0#64
  hr9 : reg m1 .r9 = pb

variable {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp cell pb : BitVec 64} {sc : Scratches} {a : OpenArgs} {m m1 : MachineData} {pc : Nat} {ps : List Nat}

-- What `open` lends to `rows`: the result's place, the count of the positions, the positions.
local notation "Lf" => [(rspOf m1 + BitVec.ofNat 64 264, 24), (rspOf m1 + BitVec.ofNat 64 8, 8), (pb, 8 * ps.length)]
local notation "Rg" => rowsRegions m1 (List.length (α := K) []) ps.length a.b.ev a.b.tb a.N

/-- The callee's RSP. -/
theorem AtRows.rsp (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : (rspOf m1).toNat = (rspOf m).toNat - 656 := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  rw [hk.rsp, H.sub (by omega)]

/-- An address of the frame. -/
theorem AtRows.addr (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ {o : Nat}, o ≤ 656 → (rspOf m1 + BitVec.ofNat 64 o).toNat = (rspOf m1).toNat + o := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  intro o
  exact fun ho ↦ by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- A part of the frame does not wrap. -/
theorem AtRows.fw (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ {o n : Nat}, o + n ≤ 656 → NoWrap (rspOf m1 + BitVec.ofNat 64 o) n := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  intro o n
  exact fun ho ↦ by unfold NoWrap; rw [fa (by omega)]; omega

/-- The bytes of a part of the frame. -/
theorem AtRows.fb (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ {o n : Nat} {q : BitVec 64}, 8 ≤ o → o + n + 48 ≤ 656 → InRange (rspOf m1 + BitVec.ofNat 64 o) n q → Mine (S - 288) (kP S m) [(pb, 8 * pc)] m q ∧ ¬ scratchRet m1 Sr q ∧ scratchRet m (S - 288) q := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  have frw := fun {o n} ↦ E.fw (o := o) (n := n)
  have hpr := hk.rtPre H h8 hSr
  have hstk : ∀ q, scratchRet m1 Sr q ↔ (rspOf m1).toNat - Sr ≤ q.toNat ∧ q.toNat < (rspOf m1).toNat + 8 := fun q ↦ stk_iff hpr.1 le_rfl
  intro o n q
  exact fun h1 h2 hq ↦ by
    rw [inRange_iff (by have := frw (o := o) (n := n) (by omega); exact this), fa (by omega)] at hq
    refine ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩, fun hx ↦ ?_, H.stkR.mpr (by omega)⟩
    · have := (H.pushes h48).mp hx
      omega
    · have := (hstk q).mp hx
      omega

/-- **What `open` lends** is its own. -/
theorem AtRows.lent (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : Lent (S - 288) Sr (kP S m) [(pb, 8 * pc)] m m1 Lf := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  have frw := fun {o n} ↦ E.fw (o := o) (n := n)
  have fr := fun {o n q} ↦ E.fb (o := o) (n := n) (q := q)
  have hlive := hk.la.2.2 _ (hk.own.live _ (List.mem_singleton_self _))
  have hpb : ∀ {q}, InRange pb (8 * ps.length) q → InRange pb (8 * pc) q := fun hq ↦ Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 8 hpc)
  have pbw : NoWrap pb (8 * ps.length) := by have := hlive.2.1; unfold NoWrap at this ⊢; simp only at this; omega
  have pb8 : 8 ≤ pb.toNat := by
    have : pb.toNat ≠ 0 := fun he ↦ hlive.2.2.1 (BitVec.eq_of_toNat_eq he)
    omega
  exact fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨frw (o := 264) (n := 24) (by decide), fun q hq ↦ ⟨(fr (o := 264) (n := 24) (by decide) (by decide) hq).1, (fr (o := 264) (n := 24) (by decide) (by decide) hq).2.1⟩⟩
    · exact ⟨frw (o := 8) (n := 8) (by decide), fun q hq ↦ ⟨(fr (o := 8) (n := 8) (by decide) (by decide) hq).1, (fr (o := 8) (n := 8) (by decide) (by decide) hq).2.1⟩⟩
    · exact ⟨pbw, fun q hq ↦ ⟨.inr (.inr ⟨_, List.mem_singleton_self _, hpb hq⟩), fun hx ↦ hk.own_stk H (List.mem_singleton_self _) (hpb hq) (stk_ret H (hk.callee_ret H h8 hSr hx))⟩⟩

/-- The caller's bytes are as at the entry. -/
theorem AtRows.same (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ {q : BitVec 64} {r : BitVec 64 × Nat}, r ∈ allRo a m → InRange r.1 r.2 q → m1.dmem.get? q = m.dmem.get? q := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  intro q r
  exact fun hr hq ↦ (R.now H hk ⟨_, hr, hq⟩).1

/-- The NTT's table, as at the entry. -/
theorem AtRows.ntt (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : NttAt m1.dmem (a.w + BitVec.ofNat 64 72) a.b.ev a.b.tb a.N := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have same := fun {q r} ↦ E.same (q := q) (r := r)
  have ag : ∀ {r}, r ∈ allRo a m → ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem r.1 r.2 := fun hr i hi ↦ same hr (inRange_lt' hi)
  have agw : ∀ {o n}, o + n ≤ 176 → ∀ i < n, m1.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ag (inA hww) _ (by show _ < 176; omega)
  have agr : ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem a.w codewordBytes := fun i hi ↦ ag (inA hww) i (by have : i < 72 := hi; show i < 176; omega)
  obtain ⟨w, xs, ecw, -, hx0⟩ := cw_buf h.witness.codeword h.witness.tag (by decide)
  have ecw1 : CodewordBuf m1.dmem a.w = some (w, 8 * xs.length) := (codewordBuf_agree agr).trans ecw
  have hreg : a.regions m = [(reg m .rdi, 48), (a.w, 176), (a.q, 8 * a.qs.length), (8#64, 0), (w, 8 * xs.length), (a.b.ev, 8 * (nttEvals a.N).length), (a.b.tb, tableBytes * a.N),
      (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length)] := by unfold OpenArgs.regions; rw [ecw]; rfl
  have hcb : (w, 8 * xs.length) ∈ a.regions m := by rw [hreg]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hev : (a.b.ev, 8 * (nttEvals a.N).length) ∈ a.regions m := List.mem_append_right _ (.head _)
  have htb : (a.b.tb, tableBytes * a.N) ∈ a.regions m := List.mem_append_right _ (.tail _ (.head _))
  have hzr : (8#64, 0) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine ProverAsm.Commit.X64.Keep.nttAt_agree h.witness.ntt (by have := shiftN hwn; unfold NoWrap at hwn ⊢; rw [this]; show _ + 48 ≤ _; omega) fun q ⟨r, hr, hq⟩ ↦ ?_
  unfold nttRegions at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact agw (o := 72) (n := 48) (by decide) i hi
  · exact same (inA hev) hq
  · exact same (inA htb) hq

/-- The codeword, as at the entry. -/
theorem AtRows.cw (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : CodewordAt m1.dmem a.w a.N a.start rowWords a.lane [] := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have same := fun {q r} ↦ E.same (q := q) (r := r)
  have ag : ∀ {r}, r ∈ allRo a m → ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem r.1 r.2 := fun hr i hi ↦ same hr (inRange_lt' hi)
  have agw : ∀ {o n}, o + n ≤ 176 → ∀ i < n, m1.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ag (inA hww) _ (by show _ < 176; omega)
  have agr : ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem a.w codewordBytes := fun i hi ↦ ag (inA hww) i (by have : i < 72 := hi; show i < 176; omega)
  obtain ⟨w, xs, ecw, -, hx0⟩ := cw_buf h.witness.codeword h.witness.tag (by decide)
  have ecw1 : CodewordBuf m1.dmem a.w = some (w, 8 * xs.length) := (codewordBuf_agree agr).trans ecw
  have hreg : a.regions m = [(reg m .rdi, 48), (a.w, 176), (a.q, 8 * a.qs.length), (8#64, 0), (w, 8 * xs.length), (a.b.ev, 8 * (nttEvals a.N).length), (a.b.tb, tableBytes * a.N),
      (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length)] := by unfold OpenArgs.regions; rw [ecw]; rfl
  have hcb : (w, 8 * xs.length) ∈ a.regions m := by rw [hreg]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hev : (a.b.ev, 8 * (nttEvals a.N).length) ∈ a.regions m := List.mem_append_right _ (.head _)
  have htb : (a.b.tb, tableBytes * a.N) ∈ a.regions m := List.mem_append_right _ (.tail _ (.head _))
  have hzr : (8#64, 0) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact codewordAt_agree h.witness.codeword agr (fun r hr ↦ by rw [ecw] at hr; obtain rfl := Option.mem_some_iff.mp hr; exact ag (inA hcb)) fun _ ↦ rfl

/-- **The regions of the call.** -/
theorem AtRows.regs (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∃ w, ∃ xs : List K, 0 < xs.length ∧
    a.regions m = [(reg m .rdi, 48), (a.w, 176), (a.q, 8 * a.qs.length), (8#64, 0), (w, 8 * xs.length), (a.b.ev, 8 * (nttEvals a.N).length), (a.b.tb, tableBytes * a.N),
      (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length)] ∧
    Rg = [(rspOf m1 + BitVec.ofNat 64 264, 24), (a.w, 72), (8#64, 0), (pb, 8 * ps.length), (w, 8 * xs.length), (a.w + BitVec.ofNat 64 72, 48),
      (a.b.ev, 8 * (nttEvals a.N).length), (a.b.tb, tableBytes * a.N)] := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have same := fun {q r} ↦ E.same (q := q) (r := r)
  have ag : ∀ {r}, r ∈ allRo a m → ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem r.1 r.2 := fun hr i hi ↦ same hr (inRange_lt' hi)
  have agw : ∀ {o n}, o + n ≤ 176 → ∀ i < n, m1.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ag (inA hww) _ (by show _ < 176; omega)
  have agr : ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem a.w codewordBytes := fun i hi ↦ ag (inA hww) i (by have : i < 72 := hi; show i < 176; omega)
  obtain ⟨w, xs, ecw, -, hx0⟩ := cw_buf h.witness.codeword h.witness.tag (by decide)
  have ecw1 : CodewordBuf m1.dmem a.w = some (w, 8 * xs.length) := (codewordBuf_agree agr).trans ecw
  have hreg : a.regions m = [(reg m .rdi, 48), (a.w, 176), (a.q, 8 * a.qs.length), (8#64, 0), (w, 8 * xs.length), (a.b.ev, 8 * (nttEvals a.N).length), (a.b.tb, tableBytes * a.N),
      (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length)] := by unfold OpenArgs.regions; rw [ecw]; rfl
  have hcb : (w, 8 * xs.length) ∈ a.regions m := by rw [hreg]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hev : (a.b.ev, 8 * (nttEvals a.N).length) ∈ a.regions m := List.mem_append_right _ (.head _)
  have htb : (a.b.tb, tableBytes * a.N) ∈ a.regions m := List.mem_append_right _ (.tail _ (.head _))
  have hzr : (8#64, 0) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine ⟨w, xs, hx0, hreg, ?_⟩
  unfold rowsRegions nttRegions
  rw [hdi, hdx, hcx, hr9, hsi, ecw1]
  rfl

/-- Each is lent or the caller's. -/
theorem AtRows.mem (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ r ∈ Rg, r ∈ Lf ∨ Cal (a.regions m) a.w r := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  obtain ⟨w, xs, hx0, hreg, hrs⟩ := E.regs
  have hcb : (w, 8 * xs.length) ∈ a.regions m := by rw [hreg]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hev : (a.b.ev, 8 * (nttEvals a.N).length) ∈ a.regions m := List.mem_append_right _ (.head _)
  have htb : (a.b.tb, tableBytes * a.N) ∈ a.regions m := List.mem_append_right _ (.tail _ (.head _))
  have hzr : (8#64, 0) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact fun r hr ↦ by
    rw [hrs] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by simp)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inl hzr)
    · exact .inl (by simp)
    · exact .inr (.inl hcb)
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inl hev)
    · exact .inr (.inl htb)

/-- **The bytes of the regions** are none that `rows` may not have. -/
theorem AtRows.bytes (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ {q : BitVec 64}, InRegions Rg q → ¬ σ1.own q ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ (DispatchReads pool wp T cell m1.dmem q ∨ WorkerMem σ1 wp T sc.tbs m1.dmem q) ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel ∧ GotApart q 1 := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have R1 := R.sub (ts' := tableRegions runLayersTables) fun r hr ↦ inT (t1 hr)
  have stk1 : ∀ {q}, ¬ scratchRet m (S - 288) q → ¬ scratchRet m1 Sr q := fun hn hx ↦ hn (stk_ret H (hk.callee_ret H h8 hSr hx))
  have hL := E.lent
  have hmem := E.mem
  intro q
  exact fun ⟨r, hr, hq⟩ ↦ by
    rcases hmem r hr with hr | hr
    · obtain ⟨n1, n2, n3, -, n5, n6⟩ := hL.now H hk h48 ⟨r, hr, hq⟩
      exact ⟨n1, n2, n3, n5, fun l hl i hi hin ↦ n6 l hl i hi (ProverAsm.Whir.Rec.OpenLater.eq_one hin).symm⟩
    · obtain ⟨r', hr', hq', -⟩ := hr.byte hww hq
      obtain ⟨-, -, n3, n4, n5, -⟩ := R.now H hk ⟨r', inA hr', hq'⟩
      exact ⟨n3, n4, n5, (R.free q ⟨r', inA hr', hq'⟩).2.2.2, fun l hl i hi hin ↦ (R.off r' (inA hr')).2 l hl i hi (ProverAsm.Whir.Rec.OpenLater.eq_one hin ▸ hq')⟩

/-- The frame is apart from what is off the stack. -/
theorem AtRows.offF (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ {o n : Nat} {b : BitVec 64} {k : Nat}, o + n ≤ 656 → OffStack m (S - 288) b k → Apart (rspOf m1 + BitVec.ofNat 64 o) n b k := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  have frw := fun {o n} ↦ E.fw (o := o) (n := n)
  intro o n b k
  exact fun ho hb ↦ by
    have := hb.2
    unfold Apart at this ⊢
    rw [H.sub le_rfl] at this
    rw [fa (by omega)]
    omega

/-- The positions are apart from what the caller has. -/
theorem AtRows.pbA (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ {r : BitVec 64 × Nat}, r ∈ allRo a m → 0 < r.2 → Apart pb (8 * ps.length) r.1 r.2 := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hlive := hk.la.2.2 _ (hk.own.live _ (List.mem_singleton_self _))
  have hpb : ∀ {q}, InRange pb (8 * ps.length) q → InRange pb (8 * pc) q := fun hq ↦ Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 8 hpc)
  have pbw : NoWrap pb (8 * ps.length) := by have := hlive.2.1; unfold NoWrap at this ⊢; simp only at this; omega
  have pb8 : 8 ≤ pb.toNat := by
    have : pb.toNat ≠ 0 := fun he ↦ hlive.2.2.1 (BitVec.eq_of_toNat_eq he)
    omega
  have hL := E.lent
  intro r
  exact fun hr h0 ↦ Fragment.apart_of_disjoint (by omega) h0 pbw (R.off r hr).1.1 fun q hq hq' ↦
    hL.ro H hk R ⟨(pb, 8 * ps.length), by simp, hq⟩ ⟨r, hr, hq'⟩

/-- **The regions are apart.** -/
theorem AtRows.pair (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : List.Pairwise (fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2) Rg := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  have frw := fun {o n} ↦ E.fw (o := o) (n := n)
  have hlive := hk.la.2.2 _ (hk.own.live _ (List.mem_singleton_self _))
  have hpb : ∀ {q}, InRange pb (8 * ps.length) q → InRange pb (8 * pc) q := fun hq ↦ Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 8 hpc)
  have pbw : NoWrap pb (8 * ps.length) := by have := hlive.2.1; unfold NoWrap at this ⊢; simp only at this; omega
  have pb8 : 8 ≤ pb.toNat := by
    have : pb.toNat ≠ 0 := fun he ↦ hlive.2.2.1 (BitVec.eq_of_toNat_eq he)
    omega
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  obtain ⟨w, xs, hx0, hreg, hrs⟩ := E.regs
  have hcb : (w, 8 * xs.length) ∈ a.regions m := by rw [hreg]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hev : (a.b.ev, 8 * (nttEvals a.N).length) ∈ a.regions m := List.mem_append_right _ (.head _)
  have htb : (a.b.tb, tableBytes * a.N) ∈ a.regions m := List.mem_append_right _ (.tail _ (.head _))
  have hzr : (8#64, 0) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have offF := fun {o n b k} ↦ E.offF (o := o) (n := n) (b := b) (k := k)
  have offA : ∀ r ∈ a.regions m, OffStack m (S - 288) r.1 r.2 := fun r hr ↦ (R.off r (inA hr)).1
  have pairA := h.apart.1.2
  rw [hreg] at pairA
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at pairA
  obtain ⟨-, ⟨-, w1, w2, w3, w4, -⟩, -, ⟨z1, z2, z3, -⟩, ⟨c1, c2, -⟩, ⟨e1, -⟩, -⟩ := pairA
  have sub1 : ∀ {b k}, Apart a.w 176 b k → Apart a.w 72 b k ∧ Apart (a.w + BitVec.ofNat 64 72) 48 b k := fun ha ↦ by
    have := shiftN hwn
    unfold Apart at ha ⊢
    rw [this]
    omega
  have pbA := fun {r} ↦ E.pbA (r := r)
  have pbw' := pbA (inA hww) (Nat.succ_pos 175)
  have sy : ∀ {b n b' n'}, Apart b n b' n' → Apart b' n' b n := fun h ↦ h.symm
  have hfp : Apart (rspOf m1 + BitVec.ofNat 64 264) 24 pb (8 * ps.length) := offF (by decide) ⟨pbw, by
    have t := (hk.own.stack _ (List.mem_singleton_self _)).2
    unfold Apart at t ⊢; simp only at t; omega⟩
  have hfw := fun {r} (hr : Cal (a.regions m) a.w r) ↦ hr.apart hww hwn (b := rspOf m1 + BitVec.ofNat 64 264) (n := 24) fun r hr ↦ offF (by decide) (offA r hr)
  have w72 : Apart a.w 72 (a.w + BitVec.ofNat 64 72) 48 := .inl (by rw [shiftN hwn])
  have hN0 := ProverAsm.Commit.X64.Keep.nttEvals_pos h.dim
  have evp := pbA (inA hev) (Nat.mul_pos (by decide) hN0)
  have tbp := pbA (inA htb) (Nat.mul_pos (by decide) h.dim)
  have cwp := pbA (inA hcb) (Nat.mul_pos (by decide) hx0)
  rw [hrs]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
  exact ⟨⟨hfw (.inr (.inl rfl)), hfw (.inl hzr), hfp, hfw (.inl hcb), hfw (.inr (.inr rfl)), hfw (.inl hev), hfw (.inl htb)⟩,
    ⟨(sub1 w1).1, sy (by have := pbw'; unfold Apart at this ⊢; simp only at this; omega), (sub1 w2).1, w72, (sub1 w3).1, (sub1 w4).1⟩, ⟨.inl pb8, z1, sy (sub1 w1).2, z2, z3⟩,
    ⟨cwp, sy (sub1 (sy pbw')).2, evp, tbp⟩, ⟨sy (sub1 w2).2, c1, c2⟩, ⟨(sub1 w3).2, (sub1 w4).2⟩, e1⟩

/-- They are off the callee's stack. -/
theorem AtRows.offAll (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ∀ r ∈ Rg, OffStack m1 Sr r.1 r.2 := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  have frw := fun {o n} ↦ E.fw (o := o) (n := n)
  have hlive := hk.la.2.2 _ (hk.own.live _ (List.mem_singleton_self _))
  have hpb : ∀ {q}, InRange pb (8 * ps.length) q → InRange pb (8 * pc) q := fun hq ↦ Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 8 hpc)
  have pbw : NoWrap pb (8 * ps.length) := by have := hlive.2.1; unfold NoWrap at this ⊢; simp only at this; omega
  have pb8 : 8 ≤ pb.toNat := by
    have : pb.toNat ≠ 0 := fun he ↦ hlive.2.2.1 (BitVec.eq_of_toNat_eq he)
    omega
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have hL := E.lent
  have hmem := E.mem
  have offA : ∀ r ∈ a.regions m, OffStack m (S - 288) r.1 r.2 := fun r hr ↦ (R.off r (inA hr)).1
  exact fun r hr ↦ by
    rcases hmem r hr with hr | hr
    · refine offStack_of H hk h8 hSr (hL r hr).1 (fun q hq ↦ ((hL r hr).2 q hq).2) fun h0 ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact absurd h0 (Nat.succ_ne_zero 23)
      · exact absurd h0 (Nat.succ_ne_zero 7)
      · exact absurd h0 (by simp only; omega)
    · exact ⟨hr.noWrap hww fun r hr ↦ (offA r hr).1, (hr.apart hww hwn fun r hr ↦ (R.offStack H hk h8 hSr (inA hr)).2.symm).symm⟩

/-- **The regions and the tables.** -/
theorem AtRows.ro (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : RegionsRo σ1 m1 Sr Rg (tableRegions runLayersTables) := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have R1 := R.sub (ts' := tableRegions runLayersTables) fun r hr ↦ inT (t1 hr)
  have offF := fun {o n b k} ↦ E.offF (o := o) (n := n) (b := b) (k := k)
  have pbA := fun {r} ↦ E.pbA (r := r)
  have hmem := E.mem
  have hpair := E.pair
  have offAll := E.offAll
  have hN := fun {q} ↦ E.bytes (q := q)
  refine ⟨⟨fun r hr ↦ ⟨offAll r hr, fun i hi ↦ (hN ⟨r, hr, inRange_lt' hi⟩).1, gotApart_bytes fun q hq ↦ (hN ⟨r, hr, hq⟩).2.2.2.2⟩, hpair⟩,
    fun t ht ↦ ⟨R1.offStack H hk h8 hSr ht, fun i hi ↦ (R1.now H hk ⟨t, ht, inRange_lt' hi⟩).2.2.1, (R1.off t ht).2⟩, fun t ht r hr ↦ ?_⟩
  have t0 : 0 < t.2 := by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact runTables_pos u hu
  rcases hmem r hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (offF (o := 264) (n := 24) (by decide) (R1.off t ht).1).symm
    · exact (offF (o := 8) (n := 8) (by decide) (R1.off t ht).1).symm
    · exact (pbA (inT (t1 ht)) t0).symm
  · exact hr.apart hww hwn fun r hr ↦ h.apart.2.2 t (t1 ht) r hr

/-- The scratches are apart from them. -/
theorem AtRows.scr (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : ScratchPre T sc (Rg ++ tableRegions runLayersTables) := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have R1 := R.sub (ts' := tableRegions runLayersTables) fun r hr ↦ inT (t1 hr)
  have hmem := E.mem
  have hN := fun {q} ↦ E.bytes (q := q)
  exact fun q hq ⟨r, hr, hin⟩ ↦
    (List.mem_append.mp hr).elim (fun hr ↦ (hN ⟨r, hr, hin⟩).2.1 hq) fun hr ↦ (R1.now H hk ⟨r, hr, hin⟩).2.2.2.1 hq

/-- The panic counter is. -/
theorem AtRows.pan (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : PanicFree Sr (Rg ++ tableRegions runLayersTables ++ sc.regions T) m1 := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have R1 := R.sub (ts' := tableRegions runLayersTables) fun r hr ↦ inT (t1 hr)
  have hmem := E.mem
  have hN := fun {q} ↦ E.bytes (q := q)
  have hL0 : Lent (S - 288) Sr (kP S m) [(pb, 8 * pc)] m m1 [] := fun _ hr ↦ absurd hr List.not_mem_nil
  have b := hL0.panicFree H hk h48 h8 hSr h.panic.1.1 R1
  refine ⟨b.1, fun q hq ⟨r, hr, hin⟩ ↦ ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', hq'⟩ := hq
      rw [List.mem_singleton.mp hr'] at hq'
      exact (hN ⟨r, hr, hin⟩).2.2.1 (.inl (.inr (.inr (.inr (.inr hq')))))
    · exact b.2 q hq ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hin⟩
  · exact b.2 q hq ⟨r, List.mem_append_right _ hr, hin⟩

/-- What the pool uses is. -/
theorem AtRows.sh (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : SharedApart σ1 Sr pool wp T cell sc (Rg ++ tableRegions runLayersTables) m1 (tableRegions runLayersTables) := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have R1 := R.sub (ts' := tableRegions runLayersTables) fun r hr ↦ inT (t1 hr)
  have hmem := E.mem
  have hN := fun {q} ↦ E.bytes (q := q)
  have hL := E.lent
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hL.sharedApart H hk h48 h8 hSr R1
  refine ⟨b1, b2, b3, fun q hq ↦ ?_, fun ht q hq ↦ ?_, b6⟩
  · obtain ⟨d1, d2, d3, d4⟩ := b4 q hq
    refine ⟨d1, d2, d3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact d4 ⟨r, List.mem_append_left _ hr, hin⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact (hN ⟨r, hr, hin⟩).2.2.1 hq
      · exact d4 ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), hin⟩
  · obtain ⟨d1, d2, d3, d4, d5⟩ := b5 ht q hq
    refine ⟨d1, d2, d3, d4, fun r hr hin ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases hmem r hr with hr | hr
      · exact d5 r (List.mem_append_left _ hr) hin
      · exfalso
        obtain ⟨r', hr', hq', -⟩ := hr.byte hww hin
        have ht' := (h.shared.2.2.2.2.1 ht q hq).2.2.2.2 r' (List.mem_append_left _ hr') hq'
        exact not_both_of_apart (h.apart.2.2 r' ht' r' hr') (h.apart.1.1 r' hr').1.1 (h.apart.1.1 r' hr').1.1 hq' hq'
    · exact hr

/-- **The precondition of `rows`.** -/
theorem AtRows.pre (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : RowsPre rt Sr σ1 T pool wp cell sc a.N a.start rowWords a.lane [] ps m1 := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  have frw := fun {o n} ↦ E.fw (o := o) (n := n)
  have fr := fun {o n q} ↦ E.fb (o := o) (n := n) (q := q)
  have hpr := hk.rtPre H h8 hSr
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have R1 := R.sub (ts' := tableRegions runLayersTables) fun r hr ↦ inT (t1 hr)
  have vsub : ∀ r ∈ vtableRegions (dispatchVtables rowsVtables), r ∈ allRo a m := fun r hr ↦ inO (List.mem_append_right _ hr)
  have idx1 : (addrOf inTaskTlsIndexLabel, 16) ∈ allRo a m := inO (List.mem_append_left _ (by simp [tlsIndexRegions]))
  have idx2 : (addrOf scratchTlsIndexLabel, 16) ∈ allRo a m := inO (List.mem_append_left _ (by simp [tlsIndexRegions]))
  have frm : ∀ {o n}, 8 ≤ o → o + n + 48 ≤ 656 → Mapped m1.dmem (rspOf m1 + BitVec.ofNat 64 o) n := fun h1 h2 i hi ↦ hk.stk_map H (fr h1 h2 (inRange_lt' hi)).2.2
  refine ⟨hk.df, (hk.rule H (by decide) (by omega)).1, hpr, hk.ready, a.b.ev, a.b.tb, hsi ▸ E.ntt, hdx ▸ E.cw, by rw [hr8]; rfl, ?_, harg.2, p0, fun i hi ↦ hr9 ▸ hus.2 i hi, p1, p2, by decide, ?_, hdi ▸ frm (o := 264) (n := 24) (by decide) (by decide),
      frm (o := 8) (n := 8) (by decide) (by decide), ?_, (R.sub vsub).vtablesAt H hk h.vtables, fun r hr ↦ (List.mem_append.mp hr).elim (R1.rodataSafe H hk r) (hk.panicSafe H r), E.ro, E.scr, E.pan, E.sh⟩
  · rw [hcx]
    exact ⟨by show 8 + 0 ≤ 2 ^ 64; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  · by_contra hn
    have h1 : 2 ^ 64 ≤ 2 ^ a.N := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 48 * 2 ^ a.N < 2 ^ 60 := h.fits
    omega
  · refine R1.tablesAt H hk h8 hSr fun t ht ↦ ?_
    obtain ⟨t2, t3, t4, t5⟩ := h.tables t (runTables_open ht)
    exact ⟨t2, t3, t4, (OffStack.less hst (Nat.sub_le _ _) ⟨t4, t5⟩).2⟩

/-- The rest that it asks. -/
theorem AtRows.more (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : RowsMore Sr σ1 T pool wp sc a.N rowWords ps m1 := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have hrm := E.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  have frw := fun {o n} ↦ E.fw (o := o) (n := n)
  have fr := fun {o n q} ↦ E.fb (o := o) (n := n) (q := q)
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have same := fun {q r} ↦ E.same (q := q) (r := r)
  have ag : ∀ {r}, r ∈ allRo a m → ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem r.1 r.2 := fun hr i hi ↦ same hr (inRange_lt' hi)
  have agw : ∀ {o n}, o + n ≤ 176 → ∀ i < n, m1.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ag (inA hww) _ (by show _ < 176; omega)
  have agr : ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem a.w codewordBytes := fun i hi ↦ ag (inA hww) i (by have : i < 72 := hi; show i < 176; omega)
  have R1 := R.sub (ts' := tableRegions runLayersTables) fun r hr ↦ inT (t1 hr)
  have stk1 : ∀ {q}, ¬ scratchRet m (S - 288) q → ¬ scratchRet m1 Sr q := fun hn hx ↦ hn (stk_ret H (hk.callee_ret H h8 hSr hx))
  have hL := E.lent
  have hN := fun {q} ↦ E.bytes (q := q)
  have hntt := E.ntt
  have vsub : ∀ r ∈ vtableRegions (dispatchVtables rowsVtables), r ∈ allRo a m := fun r hr ↦ inO (List.mem_append_right _ hr)
  have idx1 : (addrOf inTaskTlsIndexLabel, 16) ∈ allRo a m := inO (List.mem_append_left _ (by simp [tlsIndexRegions]))
  have idx2 : (addrOf scratchTlsIndexLabel, 16) ∈ allRo a m := inO (List.mem_append_left _ (by simp [tlsIndexRegions]))
  have argR : ∀ {q}, InRange (rspOf m1 + BitVec.ofNat 64 8) 8 q → InRegions Lf q := fun hq ↦ ⟨(rspOf m1 + BitVec.ofNat 64 8, 8), by simp, hq⟩
  have resR : ∀ {q}, InRange (reg m1 .rdi) 24 q → scratchRet m (S - 288) q ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel := fun hq ↦ by
    rw [hdi] at hq
    exact ⟨(fr (o := 264) (n := 24) (by decide) (by decide) hq).2.2, (hL.now H hk h48 ⟨(rspOf m1 + BitVec.ofNat 64 264, 24), by simp, hq⟩).2.2.2.2.1⟩
  have hcell : sc.tbs 0 + addrOf workerIdDtpoffLabel = cell := h.ready.1.2.2.2.2.1.symm
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.bytes _ (.inl rfl)
  rw [hcell] at b7
  have hit := hk.task_now H (fun hx ↦ b7 (.inl hx)) h8 hSr
  have usz : ∀ {o v}, o + 8 ≤ 176 → UsizeAt m1.dmem (a.w + BitVec.ofNat 64 o) v → UsizeAt m.dmem (a.w + BitVec.ofNat 64 o) v := fun ho hu ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ (agw ho i hi).symm
  have usz0 : ∀ {v}, UsizeAt m1.dmem a.w v → UsizeAt m.dmem a.w v := fun hu ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ (ag (inA hww) i (by show i < 176; omega)).symm
  have roB : ∀ {q}, InRegions openRo q → RowsByte Sr σ1 T pool wp sc m1 q ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel := fun {q} ⟨r, hr, hq⟩ ↦ by
    obtain ⟨-, n2, n3, n4, n5, n6⟩ := R.now H hk ⟨r, inO hr, hq⟩
    exact ⟨⟨n2, n3, fun l hl i hi hin ↦ (R.off r (inO hr)).2 l hl i hi (ProverAsm.Whir.Rec.OpenLater.eq_one hin ▸ hq), stk1 n6, n4, by rw [hcell]; exact n5, fun hx ↦ n6 (resR hx).1⟩, (R.free q ⟨r, inO hr, hq⟩).2.2.2⟩
  exact
    { dispatch := (R.sub (ts' := vtableRegions (dispatchVtables rowsVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) fun r hr ↦ (List.mem_append.mp hr).elim (vsub r) fun hr ↦ by
          obtain rfl := List.mem_singleton.mp hr
          exact idx1).inlineDispatch H hk h8 hSr rfl h.index.1
      arg := by
        refine ⟨offStack_of H hk h8 hSr (frw (o := 8) (n := 8) (by decide)) (fun q hq ↦ (fr (o := 8) (n := 8) (by decide) (by decide) hq).2.1) (fun h0 ↦ absurd h0 (by decide)), fun i hi ↦ (hL.now H hk h48 (argR (inRange_lt' hi))).1, ?_⟩
        rw [hdi]
        exact .inl (by show (rspOf m1 + BitVec.ofNat 64 8).toNat + 8 ≤ _; rw [fa (by decide), fa (by decide)]; omega)
      argByte := fun q hq ↦ by
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hL.now H hk h48 (argR hq)
        refine ⟨?_, n1, fun l hl i hi hin ↦ n6 l hl i hi (ProverAsm.Whir.Rec.OpenLater.eq_one hin).symm, n4, n2, by rw [hcell]; exact n3, fun hx ↦ ?_⟩
        · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
          exact harg.1 i hi
        · rw [hdi] at hx
          exact not_both_of_apart (.inl (by show (rspOf m1 + BitVec.ofNat 64 8).toNat + 8 ≤ _; rw [fa (by decide), fa (by decide)]; omega)) (frw (o := 8) (n := 8) (by decide)) (frw (o := 264) (n := 24) (by decide)) hq hx
      inTask := ⟨hit.1, hit.2.1, b3, hit.2.2.1, hit.2.2.2.1, by rw [hcell]; exact hit.2.2.2.2, fun hx ↦ (resR hx).2 rfl⟩
      itArg := fun hx ↦ (hL.now H hk h48 (argR hx)).2.2.2.2.1 rfl
      itArgs := fun ev tb hn hx ↦ by
        rw [hsi] at hn
        obtain ⟨rfl, rfl⟩ := nttAt_unique hn hntt
        rw [hr8] at hx
        obtain ⟨r, hr, hin⟩ := hx
        rcases List.mem_append.mp hr with hr | hr
        · exact (hN ⟨r, hr, hin⟩).2.2.2.1 rfl
        · exact (R1.free _ ⟨r, hr, hin⟩).2.2.2 rfl
      itRo := h.inTaskRo
      ro := fun r hr q hq ↦ by
        refine roB ?_
        unfold rowsRo at hr
        rcases List.mem_append.mp hr with hr | hr
        · refine ⟨r, List.mem_append_left _ ?_, hq⟩
          simpa [tlsIndexRegions] using hr
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
          obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
          refine ⟨(addrOf v.1, vtableCall + 8), List.mem_append_right _ (List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩), ?_⟩
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_lt' (by have : i < 8 := hi; omega)
      record := hdx ▸ fun i hi ↦ by
        have hi : i < 72 := hi
        exact (R.now H hk ⟨_, inA hww, inRange_lt' (by show i < 176; omega)⟩).2.1
      inTaskIndex := R.tlsIndexAt H hk idx1 h.index.1
      scratchIndex := R.tlsIndexAt H hk idx2 h.index.2
      dtpoff := h.dtpoff
      cxa := hcxa
      size := by show 8 * (ps.length * 48) < 2 ^ 63; omega
      few := few
      dim := h.dim
      fits := h.fits
      subBlocks := fun h1 deep hd ↦ by
        rw [hdx] at h1 hd ⊢
        obtain ⟨s1, e, s2, s3⟩ := h.witness.sub (usz0 h1) deep (usz (o := 32) (by decide) hd)
        exact ⟨s1, e, s2, (ProverAsm.Runtime.wordOf_congr fun i hi ↦ agw (o := 64) (by decide) i hi).trans s3⟩ }


/-- The codeword is one that is kept. -/
theorem AtRows.tag (E : AtRows rt S Sr σ σ1 T pool wp cell sc a m m1 pb pc ps) : UsizeAt m1.dmem (reg m1 .rdx) 0 ∨ UsizeAt m1.dmem (reg m1 .rdx) 1 := by
  obtain ⟨h, hS, hcxa, hk, hSr, p0, p1, p2, few, hpc, al, hus, harg, hdi, hsi, hdx, hcx, hr8, hr9⟩ := id E
  have H := home h hS
  have R := roAt h hS
  have h48 : 48 ≤ S - 288 := by omega
  have h8 : 8 ≤ 656 := by decide
  have hst := h.rt.1
  have hs1 := hst.1; have hs2 := hst.2.1
  have inA : ∀ {r}, r ∈ a.regions m → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have inT : ∀ {r}, r ∈ tableRegions openTables → r ∈ allRo a m := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have inO : ∀ {r}, r ∈ openRo → r ∈ allRo a m := fun hr ↦ List.mem_append_right _ hr
  have t1 : ∀ {r}, r ∈ tableRegions runLayersTables → r ∈ tableRegions openTables := fun hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact List.mem_map.mpr ⟨t, runTables_open ht, rfl⟩
  have hww : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hwn : NoWrap a.w 176 := (h.apart.1.1 _ hww).1.1
  have same := fun {q r} ↦ E.same (q := q) (r := r)
  have ag : ∀ {r}, r ∈ allRo a m → ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem r.1 r.2 := fun hr i hi ↦ same hr (inRange_lt' hi)
  have agw : ∀ {o n}, o + n ≤ 176 → ∀ i < n, m1.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m.dmem.get? (a.w + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ag (inA hww) _ (by show _ < 176; omega)
  have agr : ProverAsm.Commit.X64.RunLayers.Agree m.dmem m1.dmem a.w codewordBytes := fun i hi ↦ ag (inA hww) i (by have : i < 72 := hi; show i < 176; omega)
  rw [hdx]
  exact h.witness.tag.imp (fun hu ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ agr i (by show i < 72; omega)) fun hu ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ agr i (by show i < 72; omega)

end

end

end ProverX64V3Clmul.Whir.LigeroOpen
