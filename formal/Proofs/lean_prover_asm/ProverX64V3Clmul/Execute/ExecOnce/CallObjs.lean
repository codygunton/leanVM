module

public import ProverX64V3Clmul.Execute.ExecOnce.Call1229
import ProverX64V3Clmul.Execute.ExecOnce.LoopStr
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the walk's objects at the call of `segments::run` (1229)

`objs_call`: `SegRunPre.objs` at the call, from the memory there (`CallMem`): the `Mem` with the public input, the `Run`
at the program's start on the parts' streams, no row and no lane.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem (HeldLaws fixedKit ObjsAt)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The blocks of the walk's objects**: the `Mem`'s, the streams', the counts' and the caller's lanes'. -/
def callBlk (H : StrHdr) (hk : VecHdr) (mf nc : Nat) (p : BitVec 64) (h : GPowHdr) (pt : VecHdr)
    (pg : Nat → BitVec 64) : List Region :=
  memBlk pt pg ((max mf 2 - 1) / 65536 + 1) h (max (nc + 2) mf) ++ H.s.block 40 ++ hsBlk nc p ++
    hk.block WalkMem.lanesBytes

/-- The walk's first state: the memory, the run, no Keccak step. -/
def callState (x : PCx) (mf nc : Nat) (v0 v1 : E) : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow ×
    ProverAsm.Model.Execute.Run × Array LeanVM.Semantics.KeccakState :=
  (pubMem (max (nc + 2) mf) (max mf 2) v0 v1, startRun x mf, #[])

end

public section

variable [Kraken.Labels] {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat}
  {tm : String → Option Nat} {lp : BitVec 64} {L : Nat} {lq : Nat → BitVec 64} {ln fs : Nat → Nat}
  {G : DataMem → Prop} {mf nc : Nat} {v0 v1 : E} {g : Nat → BitVec 64} {h : GPowHdr} {pt : VecHdr}
  {pg : Nat → BitVec 64} {d0 d : MachineData} {σ' : RtState} {bl : List Region} {R : BitVec 64 → Prop} {K : HeldLaws}
  {hk : VecHdr}

/-- **The walk's objects at the call.** `hbl`: the streams' buffer is a block of the function's; `hsh`: their names are short; `hR`: the kit's shared
reads have the program's bytes; `hE`: each stream's entries lie in them; `hv`: the caller's `Vec<Lanes>` is empty; `hK`:
what the kit says of no row and no lane; `hpt`, `hvf`: the page table's, the counts' and the lanes' buffers are aligned and
not null. -/
theorem objs_call (hro : LoopRo c) (hd : SegIn c d0 d)
    (hC : CallMem c x H ss ps hsv lp L lq ln fs G mf nc v0 v1 g h pt pg d.dmem) (hO : StrOk c H ss ps tm)
    (hP : PSt c x x.T H ss ps hsv) (hG : StrG H ss.length g) (hw : WitOf c x.wit x.we)
    (hrt : c.fr.RtNow σ' bl d) (hbl : ∀ X ∈ H.s.block 40, X ∈ bl) (hcap : 8 * pt.cap.toNat < 2 ^ 63)
    (hpt : pt.ptr ≠ 0 ∧ pt.ptr.toNat % 8 = 0) (hvf : WalkMem.VecsForm ⟨BitVec.ofNat 64 nc, g 168⟩ hk)
    (h30 : g 30 = BitVec.ofNat 64 mf) (h31 : g 31 = BitVec.ofNat 64 nc) (hmf : mf < 2 ^ 32)
    (hnc : 4 * (nc + 2) < 2 ^ 64) (hu : max (nc + 2) mf < ProverAsm.Model.Hints.maxIndex)
    (hsh : ∀ n ∈ (modelAt x x.T).1, n.utf8ByteSize < 2 ^ 32) (hR : ∀ p, ProgIn c p → R p)
    (hE : ∀ i (hi : i < (modelAt x x.T).2.1.length),
      (fixedKit R K).Entries d.dmem (entAt d.dmem H.s.ptr i) (modelAt x x.T).2.1[i])
    (hv : VecHdrAt d.dmem c.vec hk 0)
    (hK : K.Held d.dmem (runA c + 48#64) c.vec [] #[] (hk.block WalkMem.lanesBytes)) :
    ObjsAt (fixedKit R K) d.dmem (reg d .rdx) (reg d .rcx) (reg d .r8) (callState x mf nc v0 v1) []
      (callBlk H hk mf nc (g 168) h pt pg) := by
  obtain ⟨⟨⟨⟨⟨⟨hsrc, -⟩, -⟩, hstr⟩, -⟩, -⟩, hz⟩ := hC.cnt
  have hm : ∀ i < ss.length, Mapped d.dmem (H.s.ptr + BitVec.ofNat 64 (40 * i + 24)) 8 := fun i hi j hj ↦ by
    have hle := hO.sLe
    have hX := hbl (H.s.ptr, 40 * H.s.cap.toNat) (by
      rw [vec_block (n := ss.length) (by omega) hle]
      exact List.mem_singleton_self _)
    refine hrt.mapped hX ?_
    rw [addr_add]
    exact ProverX64V3Clmul.Hints.inRange_off0 (by show _ < 40 * H.s.cap.toNat; omega)
  have hrun := runAt_start hC.run hG hO.sLe hO.lt32 hw hP hstr hm h30 hmf h31 (by omega) hz
  obtain ⟨_, _, e⟩ := hP.mod
  have hsh' : ∀ i (hi : i < ss.length), ss[i].1.utf8ByteSize < 2 ^ 32 := fun i hi ↦
    hsh _ (by rw [← e]; exact List.mem_map_of_mem (List.getElem_mem hi))
  rw [hd.rdx, hd.rcx, hd.r8]
  exact objs_start hC.s (Nat.le_max_right _ _) hu hcap hpt hvf
    (fun i hi ↦ (hsrc.grp i (by rwa [List.length_replicate] at hi)).trans (hro.grpB i hi)) hro.grpAl hrun hC.run hC.rows
    (streamsAt hw hP hstr hm).1 hstr hsh' hR (by omega) hE hv hK

#guard_axioms objs_call

end

end ProverX64V3Clmul.Execute.ExecOnce
