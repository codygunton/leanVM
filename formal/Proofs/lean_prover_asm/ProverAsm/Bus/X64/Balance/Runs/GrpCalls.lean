module

public import ProverAsm.Bus.X64.Balance.Runs.HeapCalls
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverAsm.Bus.X64.BalanceCallees.GrowOne
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.RtFrame
import ProverAsm.Heavy

/-!
# The calls of `leaf::prove_balance`'s groups: `grow_one`, `memcpy`, `free`

Each from a state in the body whose RSP is 8 lower (`Body … 8`), by what the registers hold, to the state after the return.

- `term_grow`, `block_grow`: the two copies of `grow_one` return, or an allocation is refused, for a `Vec` whose new layout is valid (`GrowFits`).
- `Body.growOne`: a full `Vec` of the frame grows by such a call. `Body.memcpy`: the first bytes of a held block go to the start of another. `Body.free`: a held block is given back.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (RawVecAt GrowOnePreFor)
open ProverAsm.Contract.Bus.BalanceCallees (leafBlockGrowOneLabel termGrowOneLabel)
open ProverAsm.Bus.X64.BalanceCallees.GrowOne
open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open

public section

section
variable [Host] {k Sr : Nat} {rt : Runtime}

/-- **`RawVec<(Source, F192)>::grow_one` returns or an allocation is refused.** -/
theorem term_grow (hp : ∃ k, Placed ProverX64V3Clmul.Bus.LeafSourceGrowOne.code k) (hpf : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) : GrowOneAbortFor termGrowOneLabel 48 8 rt (Sr + 128) :=
  let ⟨_, hp⟩ := hp
  let ⟨_, hpf⟩ := hpf
  term_grow_one_abort hp (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega)

/-- **`RawVec<LeafBlock>::grow_one` returns or an allocation is refused.** -/
theorem block_grow (hp : ∃ k, Placed ProverX64V3Clmul.Bus.LeafLeafBlockGrowOne.code k) (hpf : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) : GrowOneAbortFor leafBlockGrowOneLabel 88 8 rt (Sr + 128) :=
  let ⟨_, hp⟩ := hp
  let ⟨_, hpf⟩ := hpf
  leaf_block_grow_one_abort hp (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega)

end


theorem bytesOf_at {d : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n) : BytesAt d a (NativeRustcX64.bytesOf d a n) := fun i hi ↦ by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm i (by simpa [NativeRustcX64.bytesOf] using hi))
  rw [hv]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hv, Option.getD_some]

/-- A list without its one element `b`. -/
theorem filter_mid {A B : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (h : (A ++ b :: B).Nodup) : (A ++ b :: B).filter (· ≠ b) = A ++ B := by
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp h
  obtain ⟨h4, h5⟩ := List.nodup_cons.mp h2
  have hA : A.filter (· ≠ b) = A := List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (h3 x hx b List.mem_cons_self)
  have hB : B.filter (· ≠ b) = B := List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun (e : x = b) ↦ h4 (e ▸ hx)
  rw [List.filter_append, List.filter_cons_of_neg (by simp), hA, hB]

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {Sr n : Nat}

/-- **A full `Vec` at `o` of the frame grows** by a call of its `grow_one`: its elements are in the new buffer `ts'`. -/
theorem Body.growOne {size o : Nat} {sym : Label} {ts : BitVec 64 × Nat} {R' : List (BitVec 64 × Nat)} (hj : ∃ calls, leafJobAllocs calls) (hl : sym ∈ balanceCallees) (hg : GrowOneAbortFor sym size 8 c.rt Sr) (hE : AtEntry c)
    (hb : Body c σ' lines (vb size ts ++ R') 8 st.data) (hS : Sr + 2464 ≤ c.S) (hpc : st.pc = Kraken.label! sym) (ho : o + 16 ≤ 2408) (hdi : reg st.data .rdi = bf c.m0 o) (h1 : FW c st.data o ts.2) (h2 : FW c st.data (o + 8) ts.1.toNat)
    (hfit : size * max (2 * ts.2) 4 + 8 ≤ 2 ^ 63) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ σ'' (ts' : BitVec 64 × Nat) st2, st2.pc = retOf st.data → Body c σ'' lines (vb size ts' ++ R') 0 st2.data → Stay c [(o, o + 16)] ((balancePs c.m0, 288) :: R') st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      FW c st2.data o ts'.2 → FW c st2.data (o + 8) ts'.1.toNat → ts'.2 = max (2 * ts.2) 4 → ts'.1 ≠ 0 → ts'.1.toNat % 8 = 0 → Moved st.data.dmem st2.data.dmem ts.1 ts'.1 (size * ts.2) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have H := hE.home
  let h : VecHdr := ⟨BitVec.ofNat 64 ts.2, ts.1⟩
  have hcap : h.cap.toNat = ts.2 := word_nat h1
  have hvb : vb size ts = h.block size := by
    have := vb_hdr size h
    rw [hcap] at this
    exact this
  rw [hvb] at hb
  have hk := hb.call
  have hv : RawVecAt st.data.dmem (bf c.m0 o) h := by
    refine ⟨by rw [hcap]; exact h1, ?_⟩
    rw [show bf c.m0 o + 8#64 = bf c.m0 (o + 8) from bf_off c.m0 o 8]
    exact h2
  obtain ⟨f1, d1⟩ := hb.seen_frame (n := Sr) hE (by omega) (o := o) (k := 16) (by decide) ho
  have hin : ∀ b ∈ h.block size, b ∈ h.block size ++ R' := fun b hb ↦ List.mem_append_left _ hb
  have fb : ∀ b ∈ h.block size, Fit σ' st.data Sr b := fun b hx ↦ hb.seen_own hE (by omega) (hin b hx) (own_live hk (hin b hx)).2.2.2.2.1 (Nat.le_refl _)
  have hmax : ts.2 ≤ max (2 * ts.2) 4 := by omega
  have hlt := Nat.mul_le_mul_left size hmax
  have hpre : GrowOnePreFor size c.rt Sr σ' h st.data ∧ GrowFits size h := by
    unfold GrowOnePreFor GrowFits
    rw [hdi, hcap]
    refine ⟨⟨hk.rule H (by decide) (by omega), hk.rtPre H (by decide) (by omega), hv, by omega, fun b hx ↦ ⟨hk.own.live b (hin b hx), (fb b hx).map, (fb b hx).off.1⟩,
      ⟨fun x hx ↦ ?_, ?_⟩, fun q ⟨x, hx, hq⟩ ↦ by obtain rfl := List.mem_singleton.mp hx; exact f1.own q hq, f1.got⟩, hfit⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact f1.off.1
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb.stack_wrap hE (by omega)
      · exact (fb x hx).off.1
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ (fb x hx).off.2.symm, ?_⟩⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact f1.off.2
        · exact f1.apart (fb x hx) fun q hq hq' ↦ (d1 q hq).2.1 ⟨x, hin x hx, hq'⟩
      · unfold VecHdr.block
        split
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
  have hrun := hg σ' h st.data hpre
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st2 ⟨hx, hs2⟩ ↦ ?_
  rcases hx with ⟨p1, p2, p3⟩ | p3
  · obtain ⟨σ'', h', q1, q2, q3, q4, q5, q6, q7, q8⟩ := hb.grown hE (by omega) ho hdi p3 p2
    rw [hcap] at q5 q8
    have hvb' : vb size (h'.ptr, h'.cap.toNat) = h'.block size := vb_hdr size h'
    rw [← hvb'] at q1
    have hm' : (h'.ptr, size * h'.cap.toNat) ∈ vb size (h'.ptr, h'.cap.toNat) ++ R' := by rw [vb, ite_eq_right (by simp only; omega)]; exact List.mem_append_left _ (List.mem_singleton_self _)
    have w2 := q4.2
    rw [show bf c.m0 o + 8#64 = bf c.m0 (o + 8) from bf_off c.m0 o 8] at w2
    refine cont σ'' (h'.ptr, h'.cap.toNat) st2 p1 q1 q2 q3 q4.1 w2 q5 (own_live q1.call hm').2.2.1 q7 ?_ (hs.trans hs2)
    by_cases h0 : ts.2 = 0
    · rw [h0]
      exact fun i hi ↦ absurd hi (by omega)
    · exact moved_bytesOf q8 (own_live hk (b := (ts.1, size * ts.2)) (by rw [← hvb, vb, ite_eq_right h0]; exact List.mem_append_left _ (List.mem_singleton_self _))).1
  · exact .done _ (hR st2 (refused_sub hj hl hs hpc hs2 p3))

/-- **A call of `memcpy`**: the first `n` bytes of the held block `y` go to the start of the held block `x`. -/
theorem Body.memcpy {x y : BitVec 64 × Nat} (hcpy : MemcpySpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines own 8 st.data) (hS : Sr + 2464 ≤ c.S) (hpc : st.pc = Kraken.label! "memcpy") (hx : x ∈ own) (hy : y ∈ own) (hne : x ≠ y)
    (hdi : reg st.data .rdi = x.1) (hsi : reg st.data .rsi = y.1) (hdx : (reg st.data .rdx).toNat = n) (h0 : 0 < n) (hn : n ≤ x.2) (hn' : n ≤ y.2) (hs : Reaches s0 st)
    (cont : ∀ st2, st2.pc = retOf st.data → Body c σ' lines own 0 st2.data → (∀ keep : List (BitVec 64 × Nat), (∀ b' ∈ keep, b' ∈ own ∧ b' ≠ x) → Stay c [] ((balancePs c.m0, 288) :: keep) st.data st2.data) → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      Moved st.data.dmem st2.data.dmem y.1 x.1 n → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have H := hE.home
  have hk := hb.call
  have f1 := hb.seen_own (n := Sr) hE hS hx h0 hn
  have f2 := hb.seen_own (n := Sr) hE hS hy h0 hn'
  have a1 := hk.rtPre H (by decide) hS
  have a0 := hk.rtPre H (Sr := 0) (by decide) (by omega)
  have sub : ∀ {b : BitVec 64 × Nat} {q : BitVec 64}, n ≤ b.2 → InRange b.1 n q → InRange b.1 b.2 q := fun h hq ↦ Nat.lt_of_lt_of_le hq h
  have hd : ∀ q, InRange x.1 n q → ¬ InRange y.1 n q := fun q hq hq' ↦ hne (own_eq hk hx hy (sub hn hq) (sub hn' hq'))
  have noStk : ∀ q, InRange x.1 n q → ¬ scratchRet st.data Sr q := fun q hq hx' ↦ hk.own_stk H hx (sub hn hq) (stk_ret H (hk.callee_ret H (by decide) hS hx'))
  have hpre : MemcpyPre st.data := by
    refine ⟨a0.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hdi, hsi, hdx]
    · exact f1.map
    · exact f2.map
    · exact f1.off.1
    · exact f2.off.1
    · exact f1.apart f2 hd
    · have f0 := hb.seen_own (n := 0) hE (by omega) hx h0 hn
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
  have hmine : ∀ q, InRange x.1 n q → Mine c.S (balancePs c.m0) own c.m0 q := fun q hq ↦ .inr (.inr ⟨x, hx, sub hn hq⟩)
  refine cont st2 p1 (hb.rtCall (old := []) (new := []) hE (Sr := Sr) (by omega) hk2.post hk2.hole hsp' hk2.df (fun b ↦ by simp) (fun _ hb ↦ absurd hb List.not_mem_nil) hmine (fun q hq ho ↦ absurd ho (f1.own q hq)) (fun _ h ↦ h.elim)
    (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup hk)) (fun keep hkeep ↦ ⟨?_, ?_⟩) hk2.post.1.1 (moved_bytesOf hby f2.map) p5
  · refine frSame_rt (L := []) H hE.args hk (by omega) hk2.post fun o ho hq ↦ ?_
    have hst := (slot_cases H hE.args (F := 2456) (by omega) ho).1
    exact ((hk.own_src hx (sub hn hq)).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩).elim
  · exact ownSame_cons (ps_same_rt H hk (by decide) (by omega) hk2.post fun q hq hx' ↦ hk.own_ps H hx (sub hn hx') hq) (ownSame_rt H hk (by decide) (by omega) hk2.post (fun b hb ↦ (hkeep b hb).1) fun b hb q hq hx' ↦
      (hkeep b hb).2 (own_eq hk (hkeep b hb).1 hx hq (sub hn hx')))

/-- **A call of `free`** of the held block `b`: the others stay. -/
theorem Body.free {A B : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hfree : FreeSpec c.rt Sr) (hE : AtEntry c) (hb : Body c σ' lines (A ++ b :: B) 8 st.data) (hS : Sr + 2464 ≤ c.S) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1) (hs : Reaches s0 st)
    (cont : ∀ σ'' st2, st2.pc = retOf st.data → Body c σ'' lines (A ++ B) 0 st2.data → Stay c [] ((balancePs c.m0, 288) :: (A ++ B)) st.data st2.data → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hnd := own_nodup hb.call
  have hrun := free_step_all (F := 2456) hE.home hE.args hfree hS (by decide) (by decide) hb.call (b := b) (List.mem_append_right _ List.mem_cons_self) hpc hdi
    (R := fun st2 ↦ ∃ σ'', st2.pc = retOf st.data ∧ Body c σ'' lines (A ++ B) 0 st2.data ∧ Stay c [] ((balancePs c.m0, 288) :: (A ++ B)) st.data st2.data ∧ ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) fun st2 σ'' h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
      rw [filter_mid hnd] at h2 h5
      exact .done _ ⟨σ'', h1, ⟨h2, holeKept_trans hb.hole h8⟩, ⟨h4, ownSame_cons (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact h6) h5⟩, h3⟩
  exact (eventually_reaches hrun).bind fun st2 ⟨⟨σ'', a1, a2, a3, a4⟩, hs2⟩ ↦ cont σ'' st2 a1 a2 a3 a4 (hs.trans hs2)

#guard_axioms Body.growOne
#guard_axioms Body.memcpy
#guard_axioms Body.free

end

#guard_axioms term_grow
#guard_axioms block_grow

end

end ProverAsm.Bus.X64.Balance.CutState
