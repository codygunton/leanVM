import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Kit
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: its steps (x86-64)

- `Now.run`: a block of the code, run by the symbolic executor. Region 0 is the frame, the other regions are `Area`s;
- `Now.freeGot`, `Now.freeReg`: a call of `free` through its GOT slot, and through a register;
- `Now.word`: a call of `Memory::word` into the frame's slot, with `word_df`, its contract with the direction flag.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.ProveExec.Sites
open ProverX64V3Clmul.Shim.Drop (not_mem_of_prefix Blk loadW wf_of_list apart_of_off)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)
open NativeRustcX64.Sym.Cfg (freePre_live)
open ProverX64V3Clmul.Execute.Word (WordPre WordPost word_spec)

/-- **`Memory::word` keeps the direction flag**: its contract with this. -/
theorem word_df [h : Host] {k : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemoryWord.code k) (pg : BitVec 64) :
    Spec (Kraken.label! ProverX64V3Clmul.Execute.MemoryWord.entryLabel) (WordPre pg) (fun m m' ↦ WordPost pg m m' ∧ m'.df = m.df) := by
  have hs := @word_spec (stripDfHost h) k (hp.toStripDf (by decide +kernel)) pg
  rw [stripDfHost_labels h] at hs
  intro m hm
  exact (Eventually.lift_stripDf (hs m hm)).mono fun st ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩

section
variable [Host] {c : Call} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {all d ds : List Blk} {X : BitVec 64 → Prop} {q : BitVec 64} {k : Nat} {st : MachineState} {R : MachineState → Prop}

/-! ## A block of the code -/

/-- A region beside the frame. -/
structure Area (c : Call) (m : MachineData) (b : Blk) : Prop where
  mapped : Mapped m.dmem b.1 b.2
  wrap : NoWrap b.1 b.2
  apart : Apart c.base 976 b.1 b.2

/-- **The environment of a block**: region 0 the frame, then `rest`. -/
abbrev En (c : Call) (m : MachineData) (rest : List Blk) : Env := Env.ofMachine m ((c.base, 976) :: rest) (fun _ ↦ 0) 0

theorem Pt.wf (P : Pt c σ m) (hc : c.Legal) {rest : List Blk} (h : ∀ b ∈ rest, Area c m b) (hp : rest.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) : (En c m rest).WF :=
  wf_of_list (fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact P.frame hc
    · exact ⟨(h x hx).mapped, (h x hx).wrap⟩) (List.pairwise_cons.mpr ⟨fun b hb ↦ (h b hb).apart, hp⟩)

theorem Pt.sp (P : Pt c σ m) : m.regs.get64 .rsp = c.base + BitVec.ofInt 64 0 := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact P.rsp

/-- A region off the frame is an area. -/
theorem Pt.area (P : Pt c σ m) (hc : c.Legal) {b : Blk} (hm : Mapped m.dmem b.1 b.2) (hw : NoWrap b.1 b.2) (h0 : 0 < b.2) (h : ∀ q, InRange b.1 b.2 q → ¬ scratchRet c.m c.n q) : Area c m b :=
  ⟨hm, hw, (apart_of_off hw (P.frame hc).2 h0 (by decide) fun i hi hf ↦ h _ (ProverAsm.Runtime.inRange_add hi) (frame_obj hc hf)).symm⟩

/-- The block does not end in a call. -/
def noCall : Exit → Bool
  | .call _ => false
  | _ => true

/-- **A block of the code**, from the symbolic state `S0` at directive `i` to directive `e`, with what it changes. `lim` bounds what it writes, of `X`. -/
theorem Now.runW (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) (hp : Placed ec k) {i n e : Nat} {rest : List Blk} {S0 : SState} {Q : SState → Exit → Prop} {lim : List (Nat × Nat × Nat)}
    (hx : Runs (sl ec i n) S0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' lim = true ∧ noCall x = true ∧ Q S' x) (he : i + n = e) (hn : 0 < n ∧ i + n ≤ 457)
    (hlim : ∀ p ∈ lim, ∀ b sz, ((c.base, 976) :: rest)[p.1]? = some (b, sz) → ∀ q : BitVec 64, b.toNat + p.2.1 ≤ q.toNat → q.toNat < b.toNat + p.2.2 → Wr c X q)
    (hwf : (En c st.data rest).WF) (hm : Match (En c st.data rest) S0 st.data) (hpc : st.pc = Host.addrOf (k + i))
    (cont : ∀ st' S' x, Q S' x → Now c σ1 m1 all X d σ st'.data →
      (SameOutside st.data.dmem st'.data.dmem fun q ↦ ∃ p ∈ lim, ∃ b sz, ((c.base, 976) :: rest)[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) → Match (En c st.data rest) S' st'.data → PcOk (En c st.data rest) x (Host.addrOf (k + e)) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨S', x, hx, hsp, hw, hnc, hQ⟩ := hx
  have hl := ec_len
  refine hm.df_then (S' := S') (X := fun st' ↦ PcOk (En c st.data rest) x (Host.addrOf (k + e)) st') ?_ fun st' ⟨hm', hpc'⟩ hdf ↦ ?_
  · refine exec_at (sl_in hp (by omega) hn.1) hx hwf (fun l h ↦ by rw [h] at hnc; cases hnc) hpc hm fun st' hm' hpc' ↦ ?_
    rw [sl_len (by omega), Nat.add_assoc, he] at hpc'
    exact .done _ ⟨hm', hpc'⟩
  · refine cont st' S' x hQ (N.write S ?_ hdf (hm'.kept hwf) ?_) (hm'.sameOutside_within hwf.toWFRo hw) hm' hpc'
    · rw [N.pt.rsp]
      exact (hm'.regs _ _ hsp).trans (by show c.base + BitVec.ofInt 64 0 = _; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    · exact (hm'.sameOutside_within hwf.toWFRo hw).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ hlim p hp b sz hb q h1 h2

/-- **A block of the code**, from the symbolic state `S0` at directive `i` to directive `e`. `lim` bounds what it writes, of `X`. -/
theorem Now.run (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) (hp : Placed ec k) {i n e : Nat} {rest : List Blk} {S0 : SState} {Q : SState → Exit → Prop} {lim : List (Nat × Nat × Nat)}
    (hx : Runs (sl ec i n) S0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' lim = true ∧ noCall x = true ∧ Q S' x) (he : i + n = e) (hn : 0 < n ∧ i + n ≤ 457)
    (hlim : ∀ p ∈ lim, ∀ b sz, ((c.base, 976) :: rest)[p.1]? = some (b, sz) → ∀ q : BitVec 64, b.toNat + p.2.1 ≤ q.toNat → q.toNat < b.toNat + p.2.2 → Wr c X q)
    (hwf : (En c st.data rest).WF) (hm : Match (En c st.data rest) S0 st.data) (hpc : st.pc = Host.addrOf (k + i))
    (cont : ∀ st' S' x, Q S' x → Now c σ1 m1 all X d σ st'.data → Match (En c st.data rest) S' st'.data → PcOk (En c st.data rest) x (Host.addrOf (k + e)) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  N.runW S hp hx he hn hlim hwf hm hpc fun st' S' x hQ N' _ ↦ cont st' S' x hQ N'

/-- A word of the frame, read by a block. -/
theorem load_frm (m : MachineData) (rest : List Blk) (o : Nat) : (En c m rest).load 0 o 8 = BitVec.ofNat 64 (wordOf m.dmem (c.base + BitVec.ofNat 64 o) 8) := by
  rw [loadW, Env.base_ofMachine m ((c.base, 976) :: rest) (fun _ ↦ 0) 0 (r := 0) rfl]
  rfl

/-- A word of an area, read by a block. -/
theorem load_area (m : MachineData) {rest : List Blk} {r : Nat} {b : Blk} (h : rest[r]? = some b) (o : Nat) : (En c m rest).load (r + 1) o 8 = BitVec.ofNat 64 (wordOf m.dmem (b.1 + BitVec.ofNat 64 o) 8) := by
  rw [loadW, Env.base_ofMachine m ((c.base, 976) :: rest) (fun _ ↦ 0) 0 (r := r + 1) h]
  rfl

/-- A label of the code is the address of its directive. -/
theorem ec_label (hp : Placed ec k) {i : Nat} {l : Label} (h : ec[i]? = some (.label l)) : Kraken.label! l = Host.addrOf (k + i) := hp.label h

/-! ## `free` -/

/-- **A call of `free`** with the next block. -/
theorem Now.free (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) {i : Nat} {b : Blk} (hE : step1 Host.exe st (Edge k i "free" st.data)) (hb : reg st.data .rdi = b.1) (hp : d ++ [b] <+: all)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + i + 1) → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → Now c σ1 m1 all X (d ++ [b]) σ' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h0 := rsp_facts S.legal
  have hS : c.S = c.n - 976 := rfl
  have hlib := contracts_up S.legal.contracts.1 (show c.rt.budget ≤ c.S by omega)
  have hpre := N.pt.rtPre S.legal
  have hb1 : b ∈ all := hp.subset (by simp)
  have hl := N.mem S hb1 (not_mem_of_prefix (r := []) hp S.nodup)
  have hlt := (N.pt.rt.2.1.2.2 b hl).2.2.2.1
  refine .step _ _ hE fun cs e ↦ ?_
  have hrdi : cs.data.regs.get64 .rdi = b.1 := (e.args .rdi (by simp)).trans hb
  refine Eventually.bind (e.ret_of (hlib.2.2.2.2.2.2.2.2.1 σ b.2) ⟨freePre_live (e.rtPre hpre) (by show (cs.data.regs.get64 .rdi, b.2) ∈ _; rw [hrdi]; exact hl) fun i hi h ↦ ?_, .of_push (N.pt.align S.legal) e.rsp (e.df.trans N.pt.df)⟩)
    fun st' ⟨h1, h2, ⟨σ', hq, hh⟩, hdf⟩ ↦ ?_
  · rw [hrdi] at h
    have h := e.scratch_in hpre.1 h
    refine S.off b hb1 _ (ProverAsm.Runtime.inRange_add hi) (.inl ?_)
    have hbt := base_toNat S.legal
    rw [scratchRet_iff (by rw [N.pt.rsp]; omega) (by rw [N.pt.rsp]; omega), N.pt.rsp] at h
    rw [stk_iff S.legal]
    omega
  · rcases hq with ⟨hz, -⟩ | ⟨-, hpost, hlive⟩
    · rw [show reg cs.data .rdi = b.1 from hrdi] at hz
      exact absurd hz (N.pt.rt.2.1.2.2 b hl).2.2.1
    · rw [show reg cs.data .rdi = b.1 from hrdi] at hpost hlive
      have er : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (hpost.regs r hr).trans (e.saved r (by cases r <;> simp_all [calleeSaved]))
      refine cont st' σ' h1 er (N.call S e hp h2 hdf ?_ (by rw [hlive]; rfl) hh)
      have eG : InBlocks [b] = InRange b.1 b.2 := by funext q; simp [InBlocks]
      rw [eG]
      exact hpost

/-- `free` through its GOT slot. -/
theorem Now.freeGot (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) (hp : Placed ec k) {i : Nat} (hok : callOk ec i (gotS "free@GOTPCREL" "free") "free" = true) (hpc : st.pc = Host.addrOf (k + i)) :
    step1 Host.exe st (Edge k i "free" st.data) := got_edge hp (by decide) (by decide +kernel) hok (N.pt.rtPre S.legal) hpc

/-- `free` through a register. -/
theorem Now.freeReg (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) (hp : Placed ec k) {i : Nat} {r : Reg64} (hok : callOk ec i (regS r "free") "free" = true) (hr : st.data.regs.get64 r = addrOf "free")
    (hpc : st.pc = Host.addrOf (k + i)) : step1 Host.exe st (Edge k i "free" st.data) := reg_edge hp hok (N.pt.rtPre S.legal).1 hr hpc

/-! ## A direct call -/

/-- A direct call from the entry's code. -/
theorem Now.direct (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) (hp : Placed ec k) {i : Nat} {l : Label} (hok : callOk ec i (init [8] [(.rsp, .ptr 0 8)]) l = true) (hpc : st.pc = Host.addrOf (k + i)) {R : MachineState → (MachineState → Prop) → Prop} [StepRel Host.exe R] :
    R st (Edge k i l st.data) := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  have hs := (N.pt.rtPre S.legal).1
  refine callOk_step hp hok (rs := []) (wf_of_list (fun x hx ↦ ?_) (List.pairwise_singleton _ _)) ?_
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨slot_mapped hs, slot_noWrap hs⟩
  · exact match_ofMachine (regions := [(rspOf m - 8#64, 8)]) ⟨rfl, trivial⟩ ⟨slot_rsp, trivial⟩ trivial trivial trivial

end

#guard_axioms word_df

end ProverX64V3Clmul.Shim.ExecuteExit
