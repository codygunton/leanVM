module

public import ProverX64V3Clmul.Ntt.Gathered.Arith
public import ProverX64V3Clmul.Ntt.Deep.DeferLayers

/-!
# `GatheredPass::run`'s task closure: `run_layers` on a gathered group

- `Ok.seg`: a buffer of the lines: words `o` to `o + m` of the scratch.
- `Grp w r s F b a d`: a group at `a` in the words of the buffer `F`, `w` words a row, word `j` of row `i` the lane
  `s j` of row `r j + i step` of block `b` (`GrpU`, `GrpS` are two of them, `grpU_iff`, `grpS_iff`).
- `rlA`: `run_layers`' arguments on a group of block `b`; `Ok.rl_pre`: its precondition at a call from the claim;
  `Ok.rl_post`: from a buffer that holds the source's group, the call leaves the pass's group `LG`.
- `Ok.fr_pre`: the stack, the runtime and the GOT slots of a callee's precondition at a call.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.Deep (wordsKs length_wordsKs ksAt_wordsKs runLayersTables_sub)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

set_option Elab.async false

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

@[expose] public section

namespace GCtx

variable (x : GCtx)

/-- **A group at `a`**: word `j < w` of row `i` is lane `s j` of the buffer's row `r j + i step` of block `b`. -/
def Grp (w : Nat) (r s : Nat → Nat) (F : ProverAsm.Model.Ntt.Buf) (b : Nat) (a : BitVec 64) (d : DataMem) : Prop :=
  ∀ i < 2 ^ x.gp.g, ∀ j < w, BytesAt d (Commit.off a (8 * (i * w + j))) (F (x.rowU b (r j) i) (s j)).toBytes

/-- `run_layers`' arguments on block `b`'s group of `w` words a row in the buffer at `a`, from the group at `src`. -/
def rlA (d : DataMem) (a : BitVec 64) (src : Option (BitVec 64)) (w b : Nat) : RunLayersArgs :=
  ⟨x.gp.D, x.gp.layer + x.gp.g, a, wordsKs d a (2 ^ x.gp.g * w), src.map fun p ↦ (p, wordsKs d p (2 ^ x.gp.g * w)), w,
    x.gp.layer, x.gp.layer, b, none⟩

end GCtx

end

public section

namespace GCtx

variable {x : GCtx}

theorem grpU_iff {F : ProverAsm.Model.Ntt.Buf} {b t : Nat} {a : BitVec 64} {d : DataMem} :
    x.GrpU F b t a d ↔ x.Grp x.n (fun _ ↦ t) id F b a d := Iff.rfl

theorem grpS_iff {F : ProverAsm.Model.Ntt.Buf} {b tb o : Nat} {a : BitVec 64} {d : DataMem} :
    x.GrpS F b tb o a d ↔ x.Grp 64 (fun j ↦ 8 * tb + j / 8 % 8) (fun j ↦ 8 * o + j % 8) F b a d := by
  unfold GrpS Grp
  have e : ∀ j < 64, j / 8 % 8 = j / 8 := fun j hj ↦ by omega
  constructor <;> intro h i hi j hj <;> have := h i hi j hj <;> simp only [e j hj] at this ⊢ <;> exact this

/-- **The model's words of a group's `run_layers`**: from the source's group, the pass's. -/
theorem layersAt_group [Host] (hx : x.Ok) {w b : Nat} (hb : b < x.hiB) {r s : Nat → Nat} (hr : ∀ j, r j < x.gp.step)
    {inp : List K}
    (hin : ∀ i < 2 ^ x.gp.g, ∀ j < w, inp.getD (i * w + j) 0 = x.G0 (x.rowU b (r j) i) (s j)) :
    ∀ i < 2 ^ x.gp.g, ∀ j < w, runLayersAt x.gp.D (x.gp.layer + x.gp.g) w x.gp.layer x.gp.layer b inp i j =
      x.LG (x.rowU b (r j) i) (s j) := by
  intro i hi j hj
  have hg := hx.gpOk.layer_g
  have e1 : x.gp.layer + x.gp.g - x.gp.layer = x.gp.g := by omega
  let buf : ProverAsm.Model.Ntt.Buf := fun i j ↦ x.G0 (x.rowU b (r j) i) (s j)
  have h1 := x.gp.runGroup_eq hg buf none b r s hr x.G0 (fun _ _ _ ↦ rfl) i hi j
  have h2 := ProverAsm.Contract.Commit.Equiv.runLayersSub_eq x.gp.D (x.gp.layer + x.gp.g) w x.gp.layer x.gp.layer b
    hx.geo.dim.2 hg le_rfl (by omega) (hx.blk_lt hb) buf none inp
    (fun i hi j hj ↦ (hin i (by rwa [e1] at hi) j hj).symm) i (by rwa [e1]) j hj
  exact h2.symm.trans h1

/-- The words of memory that holds a group are the buffer's. -/
theorem getD_wordsKs {w b : Nat} {r s : Nat → Nat} {F : ProverAsm.Model.Ntt.Buf} {a : BitVec 64} {d : DataMem}
    (h : x.Grp w r s F b a d) : ∀ i < 2 ^ x.gp.g, ∀ j < w,
      (wordsKs d a (2 ^ x.gp.g * w)).getD (i * w + j) 0 = F (x.rowU b (r j) i) (s j) := by
  intro i hi j hj
  have hlt : i * w + j < 2 ^ x.gp.g * w := by
    have := Nat.mul_le_mul_right w (show i + 1 ≤ 2 ^ x.gp.g from hi)
    rw [Nat.succ_mul] at this
    omega
  rw [wordsKs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    Option.getD_some]
  have hb := h i hi j hj
  have hmap : Mapped d (a + w64 (8 * (i * w + j))) 8 := fun u hu ↦ by
    have hu' : u < (F (x.rowU b (r j) i) (s j)).toBytes.length := by
      simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hu
    rw [show d.get? (a + w64 (8 * (i * w + j)) + w64 u) = _ from hb u hu']
    rfl
  -- two `K`s with the same eight bytes
  have key : ∀ k k' : K, (∀ u < 8, k.toBytes[u]? = k'.toBytes[u]?) → k = k' := fun k k' hk ↦
    ProverX64V3Clmul.Ntt.Transform.K.toBytes_inj (List.ext_getElem? fun u ↦ by
      by_cases hu : u < 8
      · exact hk u hu
      · rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
          simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] <;> omega)
  refine key _ _ fun u hu ↦ ?_
  have hu' : u < (F (x.rowU b (r j) i) (s j)).toBytes.length := by
    simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hu
  have h1 := ProverX64V3Clmul.Ntt.HandOver.byte_of_wordOf hmap hu
  have h2 := hb u hu'
  rw [List.getElem?_eq_getElem hu', ← h2]
  have hu2 : u < (K.ofLane (UInt64.ofNat (wordOf d (a + w64 (8 * (i * w + j))) 8))).toBytes.length := by
    simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hu
  rw [List.getElem?_eq_getElem hu2]
  exact (h1.trans (List.getElem?_eq_getElem hu2)).symm

section
variable [Host] (hx : x.Ok)
include hx

/-- **A buffer of the lines**: words `o` to `o + m`. -/
theorem Ok.seg {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} (h : RtIn x.scr d l len f) {o m : Nat} (hm : 0 < m)
    (hle : o + m ≤ 8 * len) : (Commit.off l.1 (8 * o)).toNat = l.1.toNat + 8 * o ∧ l.1.toNat + 8 * (o + m) ≤ 2 ^ 64 ∧
      l.1 ≠ 0 ∧ l.1.toNat % 64 = 0 ∧
      ∀ i < 8 * m, InRange (lineBlock l).1 (lineBlock l).2 (Commit.off l.1 (8 * o) + w64 i) := by
  obtain ⟨σ, hrt, hF, -, hR, -⟩ := h
  have hlen : len ≤ l.2 := hF.2.2.2.1.2
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hal : l.1.toNat % 64 = 0 := hF.2.2.2.2.2.1
  have hT := hR.1
  refine ⟨?_, by omega, ?_, hal, fun i hi ↦ ?_⟩
  · unfold Commit.off
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  · intro h0
    have hl := (hT x.scr.w hx.T_pos).1
    rw [ProverX64V3Clmul.Ntt.ScrCtx.linesW_self] at hl
    exact (hrt.2.1.2.2 _ (hl (by omega))).2.2.1 h0
  · rw [off_add]
    exact inRange_add' (by show 8 * o + i < 64 * l.2; omega)

/-- **What every callee's precondition asks at a call from the claim**, `Sm` bytes of stack from `n` below the entry's
RSP: the stack, its place, the runtime at its state. -/
theorem Ok.fr_pre {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
    (h : x.RunG D l len f d) {n Sm : Nat} (hrsp : rspOf d = rspOf x.m0 - w64 n) (hn : Sm + n ≤ x.S) :
    StackOk d Sm ∧ (rspOf d).toNat = (rspOf x.m0).toNat - n ∧ (∀ p, scratchRet d Sm p → scratchRet x.m0 x.S p) ∧
      ∃ σ, RtPre x.rt Sm σ d := by
  have hS := hx.S_le; have hr := hx.rsp_lt
  have e1 : (rspOf d).toNat = (rspOf x.m0).toNat - n := by rw [hrsp]; exact hx.rsp_sub (by omega)
  have hSm : Sm < 2 ^ 64 := by omega
  have e2 : (rspOf d - w64 Sm).toNat = (rspOf x.m0).toNat - n - Sm := by
    rw [BitVec.toNat_sub, toNat_n hSm, e1]
    omega
  have hstk : ∀ p, scratchRet d Sm p → scratchRet x.m0 x.S p := fun p hp ↦ by
    unfold scratchRet at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e2] at hp
    rw [hx.scratchRet_iff]
    omega
  have hso : StackOk d Sm := ⟨by omega, by omega, fun j hj ↦ h.kept _ (hx.stack_mapped (hstk _ (inRange_add' hj)))⟩
  obtain ⟨σ, hrt, -, -, hR, -⟩ := h.rtIn
  exact ⟨hso, e1, hstk, σ, hso, hrt.1, hrt.2.1, fun p hp ho ↦ hx.stack_rtMem (hstk p hp) (hR.2.2.2.1 p ho), hrt.2.2,
    fun l hl i hi hp ↦ (hx.offRt _ (.inr (hstk _ hp))).2.1 l hl i hi (inRange_one.mpr rfl)⟩

/-- A region whose bytes are none of the claim's stack is off a callee's stack. -/
theorem Ok.off_stk {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
    (h : x.RunG D l len f d) {n Sm : Nat} (hrsp : rspOf d = rspOf x.m0 - w64 n) (hn : Sm + n ≤ x.S) {a : BitVec 64}
    {m : Nat} (hnw : NoWrap a m) (hm : 0 < m) (hns : ∀ i < m, ¬ scratchRet x.m0 x.S (a + w64 i)) : OffStack d Sm a m :=
  ⟨hnw, apart_of_ne hm (by omega) fun i hi j hj e ↦
    hns i hi (e ▸ (hx.fr_pre h hrsp hn).2.2.1 _ (inRange_add' hj))⟩

/-- **`run_layers`' precondition** at a call on block `b`'s group in the buffer of the lines at word `o`, from the group
at word `os` of the lines, if any. -/
theorem Ok.rl_pre {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData}
    (h : x.RunG D l len f d) (hrsp : rspOf d = x.fb) {b : Nat} (hb : b < x.hiB) {o : Nat} (hle : o + x.group ≤ 8 * len)
    {src : Option Nat} (hsrc : ∀ os ∈ src, os + x.group ≤ o ∧ reg d .rcx = Commit.off l.1 (8 * os) ∧
      reg d .r8 = w64 x.group) (hno : src = none → reg d .rcx = 0)
    (hrdi : reg d .rdi = x.ntt) (hrsi : reg d .rsi = Commit.off l.1 (8 * o)) (hrdx : reg d .rdx = w64 x.group)
    (hr9 : reg d .r9 = w64 (x.gp.layer + x.gp.g))
    (hw1 : wordOf d.dmem (x.fb + w64 8) 8 = x.width) (hw2 : wordOf d.dmem (x.fb + w64 16) 8 = x.gp.layer)
    (hw3 : wordOf d.dmem (x.fb + w64 24) 8 = x.gp.layer) (hw4 : wordOf d.dmem (x.fb + w64 32) 8 = b)
    (hw5 : wordOf d.dmem (x.fb + w64 40) 8 = 0) :
    RunLayersPre x.Sr (x.rlA d.dmem (Commit.off l.1 (8 * o))
      (src.map fun os ↦ Commit.off l.1 (8 * os)) x.width b) d := by
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hsr := hx.sr; have h16 := hx.rsp16; have hsc := hx.sc
  have hg0 := hx.group_pos; have hglen := hx.group_le; have hlen := hx.len_le
  have hrsp' : rspOf d = rspOf x.m0 - w64 560 := hrsp
  obtain ⟨hso, hr0, hstk, σ, hrt⟩ := hx.fr_pre h hrsp' hsr
  have offs := fun {a : BitVec 64} {m : Nat} ↦ hx.off_stk h hrsp' hsr (a := a) (m := m)
  obtain ⟨-, hntt, htabs, -⟩ := hx.runG_inv h
  -- the buffer and the source, words of the lines
  obtain ⟨ha, hanw, -, -, hin⟩ := hx.seg h.rtIn hg0 hle
  have hbnw : NoWrap (Commit.off l.1 (8 * o)) (8 * x.group) := by unfold NoWrap; omega
  have hlstk : ∀ {o' m' : Nat}, 0 < m' → o' + m' ≤ 8 * len → ∀ i < 8 * m',
      ¬ scratchRet x.m0 x.S (Commit.off l.1 (8 * o') + w64 i) := fun hm' hle' i hi hs ↦
    hx.stack_rtMem hs (hx.line_rt h.rtIn ((hx.seg h.rtIn hm' hle').2.2.2.2 i hi)).1
  have hmap : ∀ {o' m' : Nat}, 0 < m' → o' + m' ≤ 8 * len → Mapped d.dmem (Commit.off l.1 (8 * o')) (8 * m') :=
    fun hm' hle' i hi ↦ (hx.line_rt h.rtIn ((hx.seg h.rtIn hm' hle').2.2.2.2 i hi)).2.1
  -- a region of the job is apart from the buffer
  have hrsA : ∀ {r : BitVec 64 × Nat}, r ∈ x.rsI → 0 < r.2 → Apart r.1 r.2 (Commit.off l.1 (8 * o)) (8 * x.group) :=
    fun {r} hr hr0 ↦ apart_of_ne hr0 (by omega) fun i hi j hj e ↦
      hx.rsI_rtMem ⟨r, hr, inRange_add' hi⟩ (by rw [e]; exact (hx.line_rt h.rtIn (hin j hj)).1)
  have htmem : ∀ tb ∈ runLayersTables, ((Kraken.label! tb.1).toBitVec, tb.2.length) ∈ x.rsI := fun tb htb ↦ by
    unfold GArgs.rsI ProverX64V3Clmul.Ntt.Transform.gaInvR
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    unfold tableRegions gatheredTables
    exact List.mem_map.mpr ⟨tb, List.mem_append_left _ (runLayersTables_sub htb), rfl⟩
  have htpos := (show ∀ tb ∈ runLayersTables, 0 < tb.2.length by decide)
  have hnmem : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.gp.D, r ∈ x.rsI := fun r hr ↦ by
    unfold GArgs.rsI ProverX64V3Clmul.Ntt.Transform.gaInvR
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  have hnpos : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.gp.D, 0 < r.2 := by
    intro r hr
    simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨n, hn⟩ : ∃ n, x.gp.D = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hx.geo.dim.1).symm⟩
    rcases hr with rfl | rfl | rfl
    · exact Nat.succ_pos 47
    · show 0 < 8 * (nttEvals x.gp.D).length
      rw [hn]
      simp only [nttEvals, List.range_succ_eq_map, List.flatMap_cons, List.length_append, evalRow, List.length_map,
        List.length_range]
      omega
    · show 0 < tableBytes * x.gp.D
      unfold tableBytes; omega
  have hframe : ∀ i < 48, scratchRet x.m0 x.S (rspOf d + w64 8 + w64 i) := fun i hi ↦ by
    rw [hrsp, NativeRustcX64.Sym.addr_add]
    exact (hx.frameByte (by omega)).2
  have hD : x.gp.layer + x.gp.g - x.gp.layer = x.gp.g := by omega
  have hgr : 2 ^ x.gp.g * x.width = x.group := rfl
  unfold RunLayersPre
  simp only [rlA, hgr, length_wordsKs, Option.map_map]
  refine ⟨h.df, by omega, hso, fun tb htb ↦ ?_, fun tb htb ↦ ?_, ?_, ?_, hrsi, by rw [hrdx, toNat_n (by omega)],
    ksAt_wordsKs hbnw (hmap hg0 hle), offs hbnw (by omega) (hlstk hg0 hle), by rw [hD]; exact hgr.symm, hx.width_pos,
    ?_,
    by rw [hr9, toNat_n (by have := hx.gpOk.layer_g; have := hx.geo.dim.2; omega)], ?_, ?_, ?_, ?_, ?_, ?_,
    by show (rspOf d).toNat + (8 + 48) ≤ 2 ^ 64; omega, ?_, le_rfl, by omega, hx.gpOk.layer_g, hx.geo.dim.2,
    hx.blk_lt hb⟩
  · -- the tables
    have hby : BytesAt d.dmem (Kraken.label! tb.1).toBitVec tb.2 :=
      htabs tb (List.mem_append_left _ (runLayersTables_sub htb))
    exact ⟨⟨hby, hx.geo.align tb htb⟩, fun i hi ↦ by rw [hby i hi]; rfl, hx.rsI_nw (htmem tb htb),
      (offs (hx.rsI_nw (htmem tb htb)) (htpos tb htb) fun i hi ↦ hx.rsI_stack ⟨_, htmem tb htb, inRange_add' hi⟩).2⟩
  · -- the tables apart from the buffer
    exact (hrsA (htmem tb htb) (htpos tb htb)).symm
  · -- `memcpy`'s GOT slot
    refine (hrt.gotAt (syms := ["memcpy"]) (List.singleton_sublist.mpr (by decide)) (fun r hr ↦ ?_)).1
    have gen : ∀ {o' : Nat}, o' + x.group ≤ 8 * len → NoWrap (Commit.off l.1 (8 * o')) (8 * x.group) ∧
        0 < 8 * x.group ∧ GotApart (Commit.off l.1 (8 * o')) (8 * x.group) := fun hle' ↦ by
      obtain ⟨ha', hn', -, -, hin'⟩ := hx.seg h.rtIn hg0 hle'
      refine ⟨by unfold NoWrap; omega, by omega, fun lb hl i hi hin2 ↦ ?_⟩
      obtain ⟨e, hj⟩ := inRange_base hin2
      exact (hx.line_rt h.rtIn (hin' _ hj)).2.2 lb hl i hi (inRange_one.mpr e.symm)
    rcases src with _ | os
    · simp only [Option.map_none, Option.toList_none, List.mem_singleton] at hr
      subst hr
      exact gen hle
    · simp only [Option.map_some, Option.toList_some, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact gen hle
      · have := (hsrc os rfl).1
        simp only [Function.comp, length_wordsKs]
        exact gen (by omega)
  · -- the table
    rw [hrdi]
    exact ⟨x.ev, x.tb, hntt, fun r hr ↦ offs (hx.rsI_nw (hnmem r hr)) (hnpos r hr) fun i hi ↦
      hx.rsI_stack ⟨r, hnmem r hr, inRange_add' hi⟩, fun r hr ↦ hrsA (hnmem r hr) (hnpos r hr)⟩
  · -- the source
    rcases src with _ | os
    · exact hno rfl
    · obtain ⟨h1, h2, h3⟩ := hsrc os rfl
      have hle' : os + x.group ≤ 8 * len := by omega
      obtain ⟨ha', hn', hl0, -, hin'⟩ := hx.seg h.rtIn hg0 hle'
      have hnw' : NoWrap (Commit.off l.1 (8 * os)) (8 * x.group) := by unfold NoWrap; omega
      simp only [Option.map_some, Function.comp, length_wordsKs]
      refine ⟨h2, fun h0 ↦ hl0 (BitVec.eq_of_toNat_eq ?_), by rw [h3, toNat_n (by omega)], trivial,
        ksAt_wordsKs hnw' (hmap hg0 hle'), offs hnw' (by omega) (hlstk hg0 hle'), ?_⟩
      · rw [h0] at ha'
        have : (0 : BitVec 64).toNat = 0 := rfl
        omega
      · unfold Apart; omega
  · show wordOf d.dmem (rspOf d + w64 (8 * 1)) 8 = _; rw [hrsp]; exact hw1
  · show wordOf d.dmem (rspOf d + w64 (8 * 2)) 8 = _; rw [hrsp]; exact hw2
  · show wordOf d.dmem (rspOf d + w64 (8 * 3)) 8 = _; rw [hrsp]; exact hw3
  · show wordOf d.dmem (rspOf d + w64 (8 * 4)) 8 = _; rw [hrsp]; exact hw4
  · show wordOf d.dmem (rspOf d + w64 (8 * 5)) 8 = _; rw [hrsp]; exact hw5
  · exact fun i hi ↦ h.kept _ (hx.stack_mapped (hframe i hi))
  · refine apart_of_ne (Nat.succ_pos 47) (by omega) fun i hi j hj e ↦ hlstk hg0 hle j hj ?_
    rw [← e]
    exact hframe i hi

/-- **After `run_layers`** on a group whose input is the source's: the buffer holds the pass's. -/
theorem Ok.rl_post {w b : Nat} (hw : w = x.width) (hb : b < x.hiB) {r s : Nat → Nat} (hr : ∀ j, r j < x.gp.step)
    {d d' : MachineData} {a : BitVec 64} {src : Option (BitVec 64)}
    (h : RunLayersPost x.Sr (x.rlA d.dmem a src x.width b) d d') (hin : x.Grp w r s x.G0 b (src.getD a) d.dmem) :
    x.Grp w r s x.LG b a d'.dmem := by
  subst hw
  intro i hi j hj
  have h1 := h.1 i (by
    show i ∈ List.range (2 ^ (x.gp.layer + x.gp.g - x.gp.layer))
    rw [show x.gp.layer + x.gp.g - x.gp.layer = x.gp.g by omega]
    exact List.mem_range.mpr hi) j hj
  have e : (x.rlA d.dmem a src x.width b).src.elim (x.rlA d.dmem a src x.width b).buf (·.2) =
      wordsKs d.dmem (src.getD a) (2 ^ x.gp.g * x.width) := by cases src <;> rfl
  rw [e] at h1
  rw [← layersAt_group hx hb hr (getD_wordsKs hin) i hi j hj]
  exact h1

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
