module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Arm
public import ProverAsm.Bus.X64.Table.Jobs.Fold
import ProverAsm.Bus.X64.Table.Jobs.EvalsClaims
import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Bus.X64.Table.Prove.Evals.Serial
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The fold of a large table: the job in the frame

- `jobF`: the job of the claims, its environment in the frame. `FoldBytes`: its bytes, `FoldWr`: those that it writes. `FoldJob.In.agree`: its memory `In` across what leaves the bytes.
- `fold_in`: the job's memory while `IN_TASK` is set.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The job**: the environment at 688 of the frame, the closures' words at 640, 1064, 1472, 1488 and 1152, and what they name. -/
def jobF (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (q : BitVec 64) (P : Ptrs) (d : Driver) (rk : E) : FoldJob where
  data := gf c.m0 688
  view := gf c.m0 640
  run := gf c.m0 1064
  mrc := gf c.m0 1472
  fcl := gf c.m0 1488
  chunks := gf c.m0 1152
  widthA := gf c.m0 1808
  blocksA := gf c.m0 1792
  rA := gf c.m0 704
  eqrP := P.eqr.1
  atOneA := gf c.m0 1016
  slots := q
  base := v.1
  T := c.T
  s := (tabOf c.a r i d).form
  state := X
  r := rk
  half := 2 ^ varAt c.a r
  eqr := (shrinkEqHigh d.eqr).toList
  atOne := oneOf c r

/-- **The bytes of the job**: what the claims read, the state's buffer, the slots. -/
def FoldBytes [Kraken.Labels] (y : FoldJob) (q : BitVec 64) : Prop := InRegions y.objs q ∨ InRange y.base (192 * (4 * y.quarter)) q ∨ InRange y.slots (896 * y.T) q

/-- **The bytes that it writes**: the lower half of the state, the slots. -/
def FoldWr (y : FoldJob) (q : BitVec 64) : Prop := InRange y.base (192 * (2 * y.quarter)) q ∨ InRange y.slots (896 * y.T) q

end

public section

/-- **The job's memory** across what leaves its bytes. -/
theorem FoldJob.In.agree [Kraken.Labels] {y : FoldJob} {d d' : DataMem} (h : y.In d) (hnw : ∀ r ∈ y.objs, NoWrap r.1 r.2) (hd : ∀ q, FoldBytes y q → d'.get? q = d.get? q) : y.In d' := by
  have at' : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ y.objs → ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := fun {a n} hr i hi ↦
    hd _ (.inl ⟨_, hr, inRange_ofNat hi (by have := hnw _ hr; unfold NoWrap at this; simp only at this; omega)⟩)
  have five : ∀ r ∈ [(y.rA, 192), (y.eqrP, 24 * y.eqr.length), (y.atOneA, 1), (y.vec (2 * y.quarter), 192 * (2 * y.quarter)), workerIdx], r ∈ y.objs := fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have hs := h.stateEnd
  have hq := h.slotsEnd
  unfold NoWrap at hs hq
  refine ⟨h.large, fun x hx i hi ↦ (h.words x hx i hi).of_agree fun j hj ↦ ?_, fun v hv ↦ x8At_agree (h.state v hv) fun q hq ↦ hd q (.inr (.inl (inRange_sub (o := 192 * v) (by omega) (by omega) hq))), h.stateEnd, h.stateAlign, h.baseNe,
    x8At_agree h.r fun q hq ↦ ?_, h.rAlign, ⟨h.eqr.1, bytesAt_agree h.eqr.2 fun i hi ↦ ?_⟩, h.eqrLen, bytesAt_agree h.atOne fun i hi ↦ at' (five _ (by simp)) i hi, ⟨bytesAt_agree h.const.1 fun i hi ↦ ?_, h.const.2⟩,
    h.idx.of_agree fun j hj ↦ ?_, h.slotsEnd, h.slotsAlign, fun w hw ↦ bytesAt_agree (h.empty w hw) fun i hi ↦ hd _ (.inr (.inr ?_))⟩
  · rw [show off x.1 (8 * i) + BitVec.ofNat 64 j = x.1 + BitVec.ofNat 64 (8 * i + j) by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact at' (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))) _ (by omega)
  · exact hd q (.inl ⟨_, five (y.rA, 192) (by simp), hq⟩)
  · have hlb : (y.eqr.flatMap E.toBytes).length = 24 * y.eqr.length := (flat_len _ 24 (fun _ ↦ rfl) _).symm
    rw [hlb] at hi
    exact at' (five _ (by simp)) i hi
  · exact at' (n := (reduceNibbles ++ reduceNibbles).length) (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_singleton.mpr rfl, rfl⟩)) i hi
  · rw [show addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 j = addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 (8 + j) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
    exact at' (n := 16) (five _ (by simp [workerIdx])) _ (by omega)
  · have hi : i < 1 := hi
    exact inRange_at y.slots (by omega) (by omega)

section
variable [Host] {c : TCall} {k r i : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {s : MachineData}

omit [Host] in
theorem foldTable_mem : FoldJob.table ∈ tableRodata := by decide +kernel

/-- The weights' number. -/
theorem JobAt.eqr_len (he : Entry c) (H : HomeC c) (h : JobAt c r i X v σ' lines P d rk sp bytes pv s) : (shrinkEqHigh d.eqr).toList.length = 8 * blocksOf c r ∧ 8 * blocksOf c r ≤ P.eqr.2 := by
  obtain ⟨z1, -⟩ := h.sizes he H
  have h1 := (he.active h.held.words.lt h.held.run h.held.lt).2.1
  have h2 := h.held.rounds.eqr.2.1
  rw [h1, z1] at h2
  rw [Array.length_toList, h1, z1]
  omega

/-- **The job's memory**, for the state with `IN_TASK` cleared. -/
theorem fold_in (he : Entry c) (H : HomeC c) (h : Tagged c r i X v q σ' lines P d rk sp bytes pv c.T s) (henv : WordsIn c (envWs c q) s) : (jobF c r i X v q P d rk).In s.dmem := by
  have J := h.st.at_
  have hk := h.st.kept
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := J.sizes he H
  obtain ⟨⟨b1, b2, b3, -⟩, vec, -⟩ := J.held.vecs he H J.buf (X := X) J.state
  have hg := H.gf_nat (o := 704) (by decide)
  have gz : ∀ o j : Nat, off (gf c.m0 o) j = gf c.m0 (o + j) := fun o j ↦ (gf_add c.m0 o j).symm
  have jw := fun {o : Nat} {x : BitVec 64} (hm : (o, x) ∈ jobWs c P v.1 (blocksOf c r) (widthOf c r i d) (2 ^ varAt c.a r / 2)) ↦ mem_of_allOf J.job hm
  have ew := fun {o : Nat} {x : BitVec 64} (hm : (o, x) ∈ envWs c q) ↦ mem_of_allOf henv hm
  have nw := fun {o : Nat} {x : BitVec 64} (hm : (o, x) ∈ endWs c) ↦ mem_of_allOf h.st.ends hm
  obtain ⟨l1, l2⟩ := J.eqr_len he H
  obtain ⟨-, w1, -, -, -, w2⟩ := own_live hk (.head _)
  obtain ⟨hT0, hT⟩ := threads_few hk
  have hn := J.held.words.lt
  have hwq : widthOf c r i d ≤ quarterOf c r i d := Nat.le_mul_of_pos_left _ z2
  have hbq : blocksOf c r ≤ quarterOf c r i d := Nat.le_mul_of_pos_right _ z3
  have hp := c.a
  have at' : ∀ {o j n : Nat} {x : BitVec 64}, FW c s (o + j) x.toNat → x.toNat = n → ProverAsm.Runtime.WordAt s.dmem (off (gf c.m0 o) j) 8 n := fun h e ↦ by rw [gz, ← e]; exact h
  have on : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ ofNat_word h
  have hrl : ∀ {t : Label × List UInt8}, t ∈ tableRodata → (addrOf t.1, t.2.length) ∈ inputs c ++ consts := fun {t} ht ↦
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
  refine ⟨?_, fun x hx ↦ ?_, fun u hu ↦ vec u (by show u < stateVecs (widthOf c r i d) _; rw [z4]; exact hu), ?_, ?_, ?_, ?_, ?_, ?_, l1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 16 ≤ 2 ^ varAt c.a r
    omega
  · simp only [FoldJob.chain, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro j hj
      match j, hj with
      | 0, _ => exact at' (o := 688) (j := 0) (ew (o := 688) (x := gf c.m0 640) (by simp [envWs])) rfl
      | 1, _ => exact at' (o := 688) (j := 8) (ew (o := 696) (x := gf c.m0 1064) (by simp [envWs])) rfl
    · intro j hj
      match j, hj with
      | 0, _ => exact at' (o := 640) (j := 0) (ew (o := 640) (x := q) (by simp [envWs])) rfl
      | 1, _ => exact at' (o := 640) (j := 8) (ew (o := 648) (x := 1) (by simp [envWs])) rfl
      | 2, _ => exact at' (o := 640) (j := 16) (ew (o := 656) (x := BitVec.ofNat 64 c.T) (by simp [envWs])) (on (by omega))
    · intro j hj
      match j, hj with
      | 0, _ =>
        show ProverAsm.Runtime.WordAt s.dmem (off (off (gf c.m0 1064) 16) (8 * 0)) 8 _
        rw [gz]
        exact at' (o := 1080) (j := 0) (nw (o := 1080) (x := gf c.m0 1472) (by simp [endWs])) rfl
    · intro j hj
      match j, hj with
      | 0, _ => exact at' (o := 1472) (j := 0) (nw (o := 1472) (x := gf c.m0 1488) (by simp [endWs])) rfl
      | 1, _ => exact at' (o := 1472) (j := 8) (nw (o := 1480) (x := gf c.m0 1152) (by simp [endWs])) rfl
    · intro j hj
      have h32 : (BitVec.ofNat 64 (32 * widthOf c r i d)).toNat = foldBlocks * widthOf c r i d := on (by omega)
      have hqu : (BitVec.ofNat 64 (blocksOf c r * widthOf c r i d)).toNat = quarterOf c r i d := on (show quarterOf c r i d < _ by omega)
      have v0 : v.1.toNat = (off v.1 (192 * (0 * quarterOf c r i d))).toNat := by rw [Nat.zero_mul, Nat.mul_zero]; exact congrArg _ (BitVec.add_zero _).symm
      match j, hj with
      | 0, _ => exact at' (o := 1152) (j := 0) (jw (o := 1152) (x := v.1) (by simp [jobWs])) v0
      | 1, _ => exact at' (o := 1152) (j := 8) (jw (o := 1160) (x := BitVec.ofNat 64 (32 * widthOf c r i d)) (by simp [jobWs])) h32
      | 2, _ => exact at' (o := 1152) (j := 16) (jw (o := 1168) (x := BitVec.ofNat 64 (blocksOf c r * widthOf c r i d)) (by simp [jobWs])) hqu
      | 3, _ => exact at' (o := 1152) (j := 24) (jw (o := 1176) (x := off v.1 (192 * (1 * (blocksOf c r * widthOf c r i d)))) (by simp [jobWs])) rfl
      | 4, _ => exact at' (o := 1152) (j := 32) (jw (o := 1184) (x := BitVec.ofNat 64 (32 * widthOf c r i d)) (by simp [jobWs])) h32
      | 5, _ => exact at' (o := 1152) (j := 40) (jw (o := 1192) (x := BitVec.ofNat 64 (blocksOf c r * widthOf c r i d)) (by simp [jobWs])) hqu
      | 6, _ => exact at' (o := 1152) (j := 48) (jw (o := 1200) (x := off v.1 (192 * (2 * (blocksOf c r * widthOf c r i d)))) (by simp [jobWs])) rfl
      | 7, _ => exact at' (o := 1152) (j := 56) (jw (o := 1208) (x := BitVec.ofNat 64 (32 * widthOf c r i d)) (by simp [jobWs])) h32
      | 8, _ => exact at' (o := 1152) (j := 64) (jw (o := 1216) (x := BitVec.ofNat 64 (blocksOf c r * widthOf c r i d)) (by simp [jobWs])) hqu
      | 9, _ => exact at' (o := 1152) (j := 72) (jw (o := 1224) (x := off v.1 (192 * (3 * (blocksOf c r * widthOf c r i d)))) (by simp [jobWs])) rfl
      | 10, _ => exact at' (o := 1152) (j := 80) (jw (o := 1232) (x := BitVec.ofNat 64 (32 * widthOf c r i d)) (by simp [jobWs])) h32
      | 11, _ => exact at' (o := 1152) (j := 88) (jw (o := 1240) (x := BitVec.ofNat 64 (blocksOf c r * widthOf c r i d)) (by simp [jobWs])) hqu
    · intro j hj
      match j, hj with
      | 0, _ => exact at' (o := 1488) (j := 0) (jw (o := 1488) (x := gf c.m0 1808) (by simp [jobWs])) rfl
      | 1, _ => exact at' (o := 1488) (j := 8) (jw (o := 1496) (x := gf c.m0 1792) (by simp [jobWs])) rfl
      | 2, _ => exact at' (o := 1488) (j := 16) (jw (o := 1504) (x := gf c.m0 704) (by simp [jobWs])) rfl
      | 3, _ => exact at' (o := 1488) (j := 24) (jw (o := 1512) (x := P.eqr.1) (by simp [jobWs])) rfl
      | 4, _ => exact at' (o := 1488) (j := 32) (jw (o := 1520) (x := BitVec.ofNat 64 (2 ^ varAt c.a r / 2)) (by simp [jobWs])) ((on (by omega)).trans (by show _ = (shrinkEqHigh d.eqr).toList.length; omega))
      | 5, _ => exact at' (o := 1488) (j := 40) (jw (o := 1528) (x := gf c.m0 1016) (by simp [jobWs])) rfl
    · intro j hj
      match j, hj with
      | 0, _ => exact at' (o := 1808) (j := 0) (jw (o := 1808) (x := BitVec.ofNat 64 (widthOf c r i d)) (by simp [jobWs])) (on (by omega))
    · intro j hj
      match j, hj with
      | 0, _ => exact at' (o := 1792) (j := 0) (jw (o := 1792) (x := BitVec.ofNat 64 (blocksOf c r)) (by simp [jobWs])) (on (by omega))
  · unfold NoWrap
    show v.1.toNat + 192 * (4 * quarterOf c r i d) ≤ _
    omega
  · show v.1.toNat % 32 = 0
    omega
  · have hv0 : 0 < v.2 := by omega
    exact (own_live (J.held.keptC H) (bufs_mem ((J.held.table he).2.symm ▸ J.held.lt) (state_mem J.buf hv0))).2.2.1
  · refine x8At_iff.mpr ⟨fun _ ↦ F192.ofE rk, fun l hl t ht ↦ ?_, fun _ _ ↦ rfl⟩
    have hj : 12 * (l / 4) + 4 * t + l % 4 < 24 := by omega
    have hw := mem_of_allOf J.lanes (a := (704 + 8 * (12 * (l / 4) + 4 * t + l % 4), limb (F192.ofE rk) ((12 * (l / 4) + 4 * t + l % 4) / 4 % 3))) (List.mem_map.mpr ⟨_, List.mem_range.mpr hj, rfl⟩)
    rw [show (12 * (l / 4) + 4 * t + l % 4) / 4 % 3 = t by omega, show 704 + 8 * (12 * (l / 4) + 4 * t + l % 4) = 704 + vecO l t by unfold vecO; omega] at hw
    intro u hu
    have h1 := ByteWord.of hw rfl u hu
    have e : gf c.m0 (704 + vecO l t) + BitVec.ofNat 64 u = gf c.m0 704 + BitVec.ofNat 64 (vecO l t + u) := by rw [gf_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg _ e.symm).trans h1
  · show (gf c.m0 704).toNat % 32 = 0
    have := H.depth
    have := H.align
    have := H.rsp
    have := H.room
    have hu : depth c.m0 = 3840 + 48 + ((rspOf c.m0).toNat - 48) % 64 := rfl
    have eB : LocalArea.bytes = 3840 := rfl
    omega
  · exact J.held.rounds.eqr.2.2
  · intro j hj
    have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    show s.dmem.get? (gf c.m0 1016 + BitVec.ofNat 64 0) = _
    rw [show gf c.m0 1016 + BitVec.ofNat 64 0 = gf c.m0 1016 from BitVec.add_zero _, J.byte]
    rfl
  · have ht := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ foldTable_mem).1
    have r2 := (he.ro_seen H hk (hrl foldTable_mem) (Nat.succ_pos 31)).2
    exact ⟨fun o ho ↦ (r2 _ (inRange_lt' ho)).trans (ht.1 o ho), ht.2⟩
  · have hi := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2
    have hr : (addrOf workerIdTlsIndexLabel, 16) ∈ inputs c ++ consts := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))))
    refine hi.of_agree fun j hj ↦ (he.ro_seen H hk hr (Nat.succ_pos 15)).2 _ ?_
    rw [show addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 j = addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 (8 + j) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
    exact inRange_lt' (by simp only; omega)
  · exact w1
  · show q.toNat % 32 = 0
    have := h.st.align
    omega
  · intro w hw j hj
    have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    exact (congrArg _ (BitVec.add_zero _)).trans (h.tags w hw)

end

end

#guard_axioms fold_in

end ProverAsm.Bus.X64.Table.Prove.Bind
