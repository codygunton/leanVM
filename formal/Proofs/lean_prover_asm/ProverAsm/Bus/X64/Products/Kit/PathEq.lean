module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.EqTable
import ProverAsm.Bus.X64.Products.Kit.PathHeap
import ProverAsm.Heavy

/-!
# `eq_table` and `posix_memalign` from a stretch
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

theorem eq_called : (calls.any fun c ↦ c.2 == some eqTableLabel) = true := by decide +kernel

theorem eq_plain : eqTableLabel ∉ stopEntries ∧ '@' ∉ eqTableLabel.toList := by decide +kernel

public section

variable [Host] {rt : Runtime} {S Sr Sc : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {n o : Nat}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t

/-- **`eq_table`** of the elements `r` in the held block `b`: a refused allocation, or its `Vec` at the word `o` of the frame and its table in a block more. -/
theorem Path.eq_table (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (Q : EqEntry S σ T pool wp tb cell sc blocks rw m0) (hspec : EqTableAbort rt Sc tb cell sc.off) (hSc : 160 ≤ Sc)
    (hS : eqStack Sc + 3184 ≤ S) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Kraken.label! eqTableLabel) (hdi : reg st.data .rdi = gf m0 o)
    (ho : o + 24 ≤ 3072) {r : List E} (hdx : reg st.data .rdx = BitVec.ofNat 64 r.length) (hlen : r.length < 59) (hr : EsAt st.data.dmem (reg st.data .rsi) r) {b : BitVec 64 × Nat}
    (hb : r.length ≠ 0 → b ∈ l1 ++ pv.block 1 ++ l2 ∧ ∀ q, InRange (reg st.data .rsi) (24 * r.length) q → InRange b.1 b.2 q) (hL : within [(o, o + 24)] L = true) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' lines'' buf, Path' L hold h0 lines'' (depth m0) l1 ((buf, 24 * 2 ^ r.length) :: l2) σ'' pv sp bytes st'.data → After m0 rw s0 st eqTableLabel [(o, o + 24)] (l1 ++ pv.block 1 ++ l2) st' →
      WordAt st'.data.dmem (gf m0 o) 8 (2 ^ r.length) → WordAt st'.data.dmem (gf m0 (o + 8)) 8 buf.toNat → WordAt st'.data.dmem (gf m0 (o + 16)) 8 (2 ^ r.length) →
      EsAt st'.data.dmem buf (LeanVM.Prover.eqTable r).toList → buf ≠ 0 → buf.toNat % 8 = 0 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have pin : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  refine eq_table_step H Q hspec hSc hS P.kept hpc hdi ho hdx hlen hr hb hs (fun st' h2 h3 ↦ stop st' (sub_stop eq_called eq_plain hs hpc h2 h3)) fun st' σ'' lines'' buf hk ha w0 w1 w2 hv hb0 hb8 ↦ ?_
  refine cont st' σ'' lines'' buf (P.after (hk.perm List.perm_middle) ha hL (fun _ h ↦ h) (fun b hb ↦ P.mem hb) (fun b hb ↦ ?_) (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨List.mem_cons_of_mem _ (pin b hb), pin b hb⟩)) ha w0 w1 w2 hv hb0 hb8
  exact (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **`posix_memalign`** of `n` bytes at a multiple of `2 ^ i`, with its answer at the word `o` of the frame: an error, or a block more. -/
theorem Path.memalign (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live)
    (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Kraken.label! "posix_memalign") {i : Nat} (hdi : reg st.data .rdi = gf m0 o) (ho : o + 8 ≤ 3072)
    (hsi : (reg st.data .rsi).toNat = 2 ^ i) (hi : 3 ≤ i) (hdx : (reg st.data .rdx).toNat = n) (hn : 0 < n) (hL : within [(o, o + 8)] L = true) (hs : Reaches s0 st)
    (null : ∀ st' σ'', (reg st'.data .rax).setWidth 32 ≠ 0 → Host.refuses → Path' L hold h0 lines (depth m0) l1 l2 σ'' pv sp bytes st'.data → After m0 rw s0 st "posix_memalign" [] (l1 ++ pv.block 1 ++ l2) st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'' (q : BitVec 64), (reg st'.data .rax).setWidth 32 = 0 → q.toNat % 2 ^ i = 0 → WordAt st'.data.dmem (gf m0 o) 8 q.toNat → Path' L hold h0 lines (depth m0) l1 ((q, n) :: l2) σ'' pv sp bytes st'.data →
      After m0 rw s0 st "posix_memalign" [(o, o + 8)] (l1 ++ pv.block 1 ++ l2) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have pin : ∀ b ∈ pv.block 1, b ∈ l1 ++ pv.block 1 ++ l2 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  refine memalign_step H hpm hSr P.kept hpc hdi ho hsi hi hdx hn hs (fun st' σ'' hx why hk ha ↦ ?_) fun st' σ'' q hx hq wq hk ha ↦ ?_
  · exact null st' σ'' hx why (P.after hk ha (by unfold within; rfl) (fun _ h ↦ h) (fun b hb ↦ P.mem hb) P.sub (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨pin b hb, pin b hb⟩)) ha
  · refine cont st' σ'' q hx hq wq (P.after (hk.perm List.perm_middle) ha hL (fun _ h ↦ h) (fun b hb ↦ P.mem hb) (fun b hb ↦ ?_) (tr_after H hps hop P.tr hk ha fun b hb ↦ ⟨List.mem_cons_of_mem _ (pin b hb), pin b hb⟩)) ha
    exact (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)

end

#guard_axioms Path.eq_table
#guard_axioms Path.memalign

end ProverAsm.Bus.X64.Products.Kit
