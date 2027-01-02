module

public import ProverAsm.Bus.X64.Table.Prove.ClaimKeep
public import ProverAsm.Contract.Commit.MleEvalPar
import ProverAsm.Heavy

/-!
# The values of a table's columns (5090 to 5302): the states between

- `evalsAt_eq`: the model's values of table `i` are the multilinears of the input's columns at the table's part of the point.
- `Mid`: the buffer of the values is there, and the words that the job's claims and the thread's own loop read. `Mid.stay`: it goes across a step that leaves these words and all blocks but the values' buffer.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Evals

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Commit.MleEvalPar (mleValue)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The input's table `i`. -/
abbrev inp (c : TCall) (i : Nat) : TableInputData := c.a.ts.getD i default

/-- The number of its columns. -/
abbrev ncols (c : TCall) (i : Nat) : Nat := (inp c i).cols.length

/-- The address of its slice of columns. -/
abbrev sliceOf (c : TCall) (i : Nat) : BitVec 64 := (c.a.bufs.getD i default).slice

/-- The table's part of the point. -/
abbrev pointOf (c : TCall) (d : Driver) (i : Nat) : List E := d.chi.take (inp c i).tau

/-- The words of `Mid`. -/
abbrev midWords : List Nat := [96, 160, 256, 576, 1488, 1536, 1544, 640, 704, 712, 720, 728]

/-- **The buffer `evp` of the values is there**, and the words that the claims read: the environment at 1488, its two words, the output's word, the closure's environment at 704. -/
structure Mid [Kraken.Labels] (c : TCall) (i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (evp : BitVec 64) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  lt : i < 6
  count : cb.length = i
  run : transcriptRun (sentAt c.a i 0) c.a.ps.sponge = some (d, sp, bytes)
  finals : Finals c σ' lines P d (evalBlocks res cb (evp, ncols c i)) sp bytes pv m
  words : WordsC c res m
  claims : ClaimsTo m.dmem res d cb
  buf : FW c m 96 evp.toNat ∧ FW c m 160 (ncols c i)
  len : FW c m 256 (ncols c i)
  tau : FW c m 576 (inp c i).tau
  align : evp.toNat % 8 = 0
  env : FW c m 1488 (tf c.m0 1536).toNat ∧ FW c m 1536 (tf c.m0 640).toNat ∧ FW c m 1544 (tf c.m0 704).toNat ∧ FW c m 640 evp.toNat
  clo : FW c m 704 (sliceOf c i).toNat ∧ FW c m 712 (ncols c i) ∧ FW c m 720 P.chi.toNat ∧ FW c m 728 (inp c i).tau

/-- The registers of the loop over the claims, and those that the values' code adds. -/
structure Regs (c : TCall) (i : Nat) (P : Ptrs) (evp : BitVec 64) (m : MachineData) : Prop where
  r13 : reg m .r13 = BitVec.ofNat 64 i
  r15 : reg m .r15 = P.tables
  rbx : reg m .rbx = BitVec.ofNat 64 c.a.n
  r12 : reg m .r12 = BitVec.ofNat 64 (24 * ncols c i)
  r14 : reg m .r14 = evp

end

public section

section
variable [Kraken.Labels] {c : TCall} {i : Nat} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res evp : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8}
  {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

theorem Entry.inp_mem (he : Entry c) (hi : i < 6) : inp c i ∈ c.a.ts := by
  have h6 := he.pre.2.2.2.2.2.1
  rw [inp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

/-- **The table's sizes**: a column at least, fewer than `2 ^ 52`; each of `2 ^ tau` words. -/
theorem Entry.inp_sizes (he : Entry c) (hi : i < 6) : 0 < ncols c i ∧ ncols c i < 2 ^ 52 ∧ (inp c i).tau ≤ c.a.n ∧ ∀ col ∈ (inp c i).cols, col.length = 2 ^ (inp c i).tau := by
  have hm := Entry.inp_mem he hi
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, -⟩ := he.pre
  exact ⟨List.length_pos_of_ne_nil (h2 _ hm).1, (h2 _ hm).2, ProverAsm.Bus.X64.Table.Prove.tau_le hm, (h1 _ hm).2.2.1⟩

/-- **The model's table** after the rounds has the input's height and columns. -/
theorem Entry.final_table (he : Entry c) (hi : i < 6) (h : transcriptRun (sentAt c.a i 0) c.a.ps.sponge = some (d, sp, bytes)) :
    (d.tables.getD i default).tau = (inp c i).tau ∧ (d.tables.getD i default).cols = (inp c i).cols.map List.toArray := by
  obtain ⟨_, _, hdr⟩ := sentAt_driver h
  obtain ⟨st, hR⟩ := he.rel le_rfl hdr
  have h6 := he.pre.2.2.2.2.2.1
  refine ⟨(hR.table i hi).tau.trans ?_, (hR.table i hi).cols⟩
  show (c.a.ts.map (·.tau)).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), inp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem Entry.point_length (he : Entry c) (hi : i < 6) (h : transcriptRun (sentAt c.a i 0) c.a.ps.sponge = some (d, sp, bytes)) : (pointOf c d i).length = (inp c i).tau := by
  obtain ⟨_, _, hdr⟩ := sentAt_driver h
  rw [pointOf, List.length_take, (he.sizes le_rfl hdr).2]
  exact Nat.min_eq_left (Entry.inp_sizes he hi).2.2.1

/-- **The model's values** are the multilinears of the input's columns. -/
theorem Entry.evals_eq (he : Entry c) (hi : i < 6) (h : transcriptRun (sentAt c.a i 0) c.a.ps.sponge = some (d, sp, bytes)) :
    evalsAt d i = (inp c i).cols.map fun col ↦ mleValue col (pointOf c d i) := by
  obtain ⟨h1, h2⟩ := Entry.final_table he hi h
  rw [evalsAt, evalsOf, h1, h2, List.map_map]
  refine List.map_congr_left fun col hc ↦ ?_
  have hl := (Entry.inp_sizes he hi).2.2.2 col hc
  show mleK col.toArray (pointOf c d i) = mleK _ _
  refine congrArg (mleK · _) (Array.ext (by rw [Array.size_ofFn, List.size_toArray, hl, Entry.point_length he hi h]) fun j h1 h2 ↦ ?_)
  rw [List.size_toArray] at h1
  rw [Array.getElem_ofFn, List.getElem_toArray, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rfl

end

section
variable [Host] {c : TCall} {i : Nat} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res evp : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8}
  {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

/-- **`Mid` across a step.** -/
theorem Mid.stay (he : Entry c) (H : HomeC c) (h : Mid c i σ' lines P d res cb evp sp bytes pv m) (s : Stay c L bs m m')
    (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) m') (hb : ∀ b ∈ P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1, b ∈ bs)
    (hc : (clearAll L midWords && (clearAll L [632, 440, 1936] && clearAll L [1344, 1352, 1360, 1280, 1288, 312, 1264, 1904]) && clearAll L [32, 224, 352, 1120]) = true := by decide) :
    Mid c i σ'' lines' P d res cb evp sp bytes pv m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have hl := h.lt
  have hn := h.count
  obtain ⟨_, _, hdr⟩ := sentAt_driver h.run
  obtain ⟨h6, hch⟩ := he.sizes le_rfl hdr
  have w := fun {o v : Nat} (ho : o ∈ midWords) (hw : FW c m o v) ↦ s.word c1 ho hw
  have hB := h.finals.body.stay he H s hk fun b hx ↦ hb b (List.mem_append_right _ hx)
  have hcb := fun b (hx : b ∈ claimBlocks res cb) ↦ hb b (List.mem_append_left _ (List.mem_append_right _ hx))
  refine ⟨hl, hn, h.run, h.finals.stay hB s h6.le hch.le (fun b hx ↦ hb b (List.mem_append_left _ (List.mem_append_left _ hx))) (by simpa only [Bool.and_eq_true] using c2), h.words.stay s c3,
    claims_keep h.claims (fun j hj ↦ ?_) fun b hx ↦ s.blocks.same (hcb b (List.mem_cons_of_mem _ hx)) le_rfl,
    ⟨w (by decide) h.buf.1, w (by decide) h.buf.2⟩, w (by decide) h.len, w (by decide) h.tau, h.align, ⟨w (by decide) h.env.1, w (by decide) h.env.2.1, w (by decide) h.env.2.2.1, w (by decide) h.env.2.2.2⟩,
    ⟨w (by decide) h.clo.1, w (by decide) h.clo.2.1, w (by decide) h.clo.2.2.1, w (by decide) h.clo.2.2.2⟩⟩
  exact (s.blocks.same (hcb (res, 6 * claimsBytes) List.mem_cons_self) le_rfl).part (claimsBytes * j) claimsBytes (by simp only [claimsBytes]; omega)

/-- **The cut**, from `Mid`, the registers and the values. -/
theorem Mid.cut (he : Entry c) (h : Mid c i σ' lines P d res cb evp sp bytes pv m) (h13 : reg m .r13 = BitVec.ofNat 64 i) (h14 : reg m .r14 = evp) (h12 : reg m .r12 = BitVec.ofNat 64 (24 * ncols c i))
    (ht : FW c m 480 P.tables.toNat) (hv : Statement.Bus.EsAt m.dmem evp (evalsAt d i)) : EvalsCut c i σ' lines P d res cb (evp, ncols c i) sp bytes pv m := by
  have hl : (evalsAt d i).length = ncols c i := by rw [Entry.evals_eq he h.lt h.run, List.length_map]
  have h1 := (Entry.final_table he h.lt h.run).1
  exact ⟨h.lt, h.count, h.run, h.finals, h.words, ⟨h.buf, ⟨hl ▸ h.len, hl.le⟩, h1 ▸ h.tau, hv, h.align⟩, ht, h13, h14, hl ▸ h12, h.claims⟩

end

end

#guard_axioms Mid.stay
#guard_axioms Mid.cut

end ProverAsm.Bus.X64.Table.Prove.Evals
