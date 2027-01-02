module

public import ProverAsm.Commit.X64.Rows.Since
public import ProverAsm.Commit.X64.Rows.TailRun

/-!
# `rows` with a dispatch: from the entry to a dispatch, and from its end to the postcondition

A byte is `Safe` if the runtime cannot change it at the entry, and if it is not on the call's stack or in the result.
What the pool reads is safe, and stays so (`Since.reads_safe`).

- `since_base`: the record at a cut before a dispatch, with the blocks that the code allocated.
- `deep_end`: from 1528, with the rows in the output, to the return and `RowsPostOff`.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)

set_option Elab.async false

@[expose] public section

/-- **A byte that nobody but the pool changes.** -/
structure Safe [Kraken.Labels] (S : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (q : BitVec 64) :
    Prop where
  rt : ¬RtMem σ0 T sc.lines m0.dmem q
  stack : ¬scratchRet m0 S q
  res : ¬InRange (reg m0 .rdi) 24 q

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start n : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {xs : List K} {w : BitVec 64}
  {m0 m : MachineData} {ls : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop}

theorem Safe.some {q : BitVec 64} (h : Safe S σ0 T sc m0 q) : (m0.dmem.get? q).isSome := by
  rcases ho : m0.dmem.get? q with _ | _
  · exact absurd (.inr (.inl (by rw [ho]; rfl))) h.rt
  · rfl

theorem Safe.mine {q : BitVec 64} (h : Safe S σ0 T sc m0 q) : Mine [] σ0 S m0 q :=
  ⟨h.some, fun ho => h.rt (.inl ho), h.stack, not_inRegions_nil⟩

/-- **What a dispatch reads at the entry, and the threads' memory, are safe.** -/
theorem shared_safe (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q)
    (hm : (m0.dmem.get? q).isSome) : Safe S σ0 T sc m0 q := by
  obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsh⟩ := hpre
  obtain ⟨h1, h2, -, h4⟩ := hsh.2.2.2.1 q hq
  refine ⟨?_, h1, fun hr => h4 ⟨(reg m0 .rdi, 24), List.mem_append_right _ (List.mem_append_left _ (by
    rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self)), hr⟩⟩
  rintro (h | h | ⟨i, hi, h⟩)
  · exact h2 h
  · exact not_none_of_some hm h
  · exact h4 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩), h⟩

/-- **A byte of a worker's thread-local storage is safe.** -/
theorem tls_safe (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hmore : RowsMore S σ0 T pool wp sc N n ps m0) {i : Nat} (hi : i < T) {q : BitVec 64} (hq : TlsByte sc i q) :
    Safe S σ0 T sc m0 q := by
  have hP := hpre.2.2.2.1
  have hmo := PoolReady.tlsByte hP hi hq
  rcases hq with hq | hq | ⟨h0, l, hl, hq⟩
  · have hr : InRegions (sc.regions T) q := Ood.inScratch_regions hi (.inl hq)
    obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hscr, -, -⟩ := hpre
    refine ⟨?_, hmore.dispatch.2.1 q hr, fun hx => hscr q hr ⟨(reg m0 .rdi, 24), List.mem_append_left _ (by
      rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self), hx⟩⟩
    rintro (h | h | ⟨j, hj, h⟩)
    · exact hmo.2 h
    · exact not_none_of_some hmo.1 h
    · have ht := hP.1.2.2.2.1 i hi
      by_cases hij : i = j
      · subst hij; exact (ht.2.2.2.1 q hq).2 h
      · exact ht.2.2.1 j hj hij q (.inl hq) (.inr h)
  · exact shared_safe hpre (.inr (.inl ⟨i, hi, .inr hq⟩)) hmo.1
  · exact shared_safe hpre (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inr ⟨l, hl, hq⟩⟩⟩)) hmo.1

/-- **What the pool reads, at any point since the entry, is safe.** -/
theorem Since.reads_safe (h : Since rt S σ0 T pool wp cell sc m0 σ ls bs W m)
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hmore : RowsMore S σ0 T pool wp sc N n ps m0)
    {q : BitVec 64} (hq : PoolReads pool wp T cell sc.tbs sc.off m.dmem q) : Safe S σ0 T sc m0 q := by
  have hP := hpre.2.2.2.1
  rcases hq with (hq | hq) | ⟨i, hi, hq⟩
  · rcases h.disp.2.2.2.1 q hq with hq | ⟨i, h0, hi, hq⟩
    · exact shared_safe hpre (.inl (.inl hq)) (PoolReady.reads_mapped hP (.inl (.inl hq)))
    · refine shared_safe hpre (.inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hq⟩⟩)) ?_
      have hl := ((hP.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1
      obtain ⟨j, hj, rfl⟩ := InRange.exists hq
      exact (hpre.2.2.1.2.2.1.2.2 _ hl).1 j hj
  · exact shared_safe hpre (.inl (.inr hq)) (PoolReady.reads_mapped hP (.inl (.inr hq)))
  · exact tls_safe hpre hmore hi (.inl hq)

/-! ## Before a dispatch -/

/-- **The record at a cut before a dispatch**, with the blocks that the code allocated. -/
theorem since_base {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hmore : RowsMore S σ0 T pool wp sc N n ps m0)
    (hW : ArmPre rt S σ0 N n ps xs w m0) (hS : 608 ≤ S) (hc : Std1 c = true) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hx : ExOk 608 [1] c [] = true)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hb : Blks rt σ0 m0 bs st.data) :
    ∃ σ, σ.live = bs ++ σ0.live ∧ Since rt S σ0 T pool wp cell sc m0 σ sc.lines bs (InRange (reg m0 .rdi) 24)
      { m0 with dmem := st.data.dmem } := by
  have hC := hW.ctx hS
  have hP := hpre.2.2.2.1
  obtain ⟨σ, hrt, hlive, hnb⟩ := hb
  have hsub : ∀ b ∈ σ0.live, b ∈ σ.live := fun b hb => by rw [hlive]; exact List.mem_append_right _ hb
  have hnew : ∀ b ∈ σ.live, b ∉ σ0.live → b ∈ bs := fun b hb hn => by
    rw [hlive] at hb
    exact (List.mem_append.mp hb).resolve_right hn
  have hbytes : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → RtMem σ0 T sc.lines m0.dmem q := fun b hb q hq => by
    obtain ⟨j, hj, rfl⟩ := InRange.exists hq
    exact ((hnb b hb).2.2.2.2 j hj).1.imp id .inl
  have hsafe : ∀ q, Safe S σ0 T sc m0 q → st.data.dmem.get? q = m0.dmem.get? q := fun q hq =>
    mine_kept hC hA (std1_dirty hc) hq.mine
  have hnl : NewLiveIn σ0 σ T sc.lines sc.lines bs := fun b hb hor => by
    rcases hor with hn | hl
    · exact .inl (hnew b hb hn)
    · exact .inr hl
  have hbase : Since rt S σ0 T pool wp cell sc m0 σ0 sc.lines [] (fun _ => False) m0 :=
    ⟨⟨⟨hpre.2.2.1.2.1, hpre.2.2.1.2.2.1, hpre.2.2.1.2.2.2.2.1⟩, fun b hb _ _ => hb, hP, fun q hq => .inl hq,
      fun i hi q hq => .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hn => absurd hb hn, fun q hq => .inl hq, rfl, rfl⟩,
      fun _ _ h => h, SameOutside.refl _ _, fun b hb hor => hor.elim (absurd hb) .inr⟩
  have hreads := fun q hq => hsafe q (hbase.reads_safe hpre hmore (q := q) hq)
  have hP' : PoolReady σ T pool wp cell sc st.data.dmem :=
    PoolReady.of_agree_lines hP hrt.threads hrt.1.2.1
      (fun i hi q hq => by
        rw [hsafe q (tls_safe hpre hmore hi (.inr hq))]; exact (PoolReady.tlsByte hP hi (.inr hq)).1)
      (fun q hq _ => hreads q hq) (fun _ _ _ hb => hsub _ hb) (fun b hb _ => hsub b hb)
      (fun q _ ho => hrt.2 q ho) (fun b hb => by
        by_cases hb0 : b ∈ σ0.live
        · exact .inl hb0
        · exact .inr fun i hi q hq hin => (tls_safe hpre hmore hi hq).rt (hbytes b (hnew b hb hb0) q hin))
      fun q ⟨_, _, hi, hx⟩ => hsafe q (tls_safe hpre hmore hi (.inr (.inl hx)))
  refine ⟨σ, hlive, ⟨hrt.1, fun b hb _ _ => hsub b hb, hP', fun q hq => ?_,
    fun i hi q hq => .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hn q hq => .inl (hbytes b (hnew b hb hn) q hq),
    fun q hq => (hrt.2 q hq).imp_right .inl, hrt.threads⟩, ?_, ?_, hnl⟩
  · exact .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of (fun hT _ hq =>
      hreads _ (.inl (.inl ⟨hT, .inr (.inl hq)⟩))) q).mp hq)
  · exact fun q hq hm => hA.kept.off q (fun ho => hq (.inl ho)) hm
  · have h := exit_frame (R := InRange (reg m0 .rdi) 24) hC hA hstd (fun r hr b z hb j hj => ?_) (lim := []) hx
      (st' := st) (by rw [List.append_nil]; exact hA.frame)
    · refine h.mono fun q hq => ?_
      rcases hq with hq | hq | hq | hq | hq
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inl hq)
      · exact .inr hq
      · exact absurd hq not_inRegions_nil
      · exact .inl (.inr (.inr (.inl hq)))
    · obtain rfl := List.mem_singleton.mp hr
      rw [region1_eq hA hc (by decide)] at hb
      cases hb
      exact inRange_lt hj

/-! ## After the last dispatch -/

omit [Host] in
/-- The rows, one after the other, are the statement's vector. -/
theorem rows_ksAt {d : DataMem} {out : BitVec 64} (hnw : NoWrap out (8 * (n * ps.length)))
    (h : ∀ t < ps.length, ∀ l < n,
      BytesAt d (off out (8 * (t * n + l))) (codewordAt N start lane (ps.getD t 0) l).toBytes) :
    KsAt d out (rowsOut N start n lane ps) := by
  refine ⟨by rw [length_rowsOut]; exact hnw, fun j hj => ?_⟩
  have hj' : j < 8 * (n * ps.length) := by rwa [Twiddle.length_flatMap_toBytes, length_rowsOut] at hj
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hj'
  have hi : j / 8 / n < ps.length := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by omega))
  have hl : j / 8 % n < n := Nat.mod_lt _ hn0
  have e1 : j / 8 / n * n + j / 8 % n = j / 8 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hb := h _ hi _ hl (j % 8) (by rw [K.toBytes, RunLayers.length_wordBytes]; omega)
  have e2 := Twiddle.getElem?_flatMap_toBytes (rowsOut N start n lane ps) (j / 8) (j % 8)
    (by rw [length_rowsOut]; omega) (Nat.mod_lt _ (by decide))
  have e3 := getD_rowsOut (N := N) (start := start) (lane := lane) hl ps _ hi
  rw [e1] at e3
  rw [e3, show 8 * (j / 8) + j % 8 = j by omega, List.getElem?_eq_getElem hj] at e2
  rw [e1, off, addr_add, show 8 * (j / 8) + j % 8 = j by omega] at hb
  rw [hb, e2]
  exact (List.getElem?_eq_getElem _).symm

/-- **The machine at 1528**, after the join: the registers and the frame that the tail reads, and the rows in `out`. -/
structure DeepJoined (k n : Nat) (m0 : MachineData) (out f : BitVec 64) (pt pl : BitVec 64 × Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1528)
  df : st.data.df = false
  rsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 600
  rbp : reg st.data .rbp ≠ 0
  r13 : reg st.data .r13 = BitVec.ofNat 64 n
  r14 : reg st.data .r14 = pt.1
  r15 : reg st.data .r15 = pl.1
  words : ∀ w ∈ tailW m0 out f, ∀ i < w.2.1,
    st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (w.1 + i)) =
      some (NativeRustcX64.Sym.byteOf w.2.2 i)
  ret : ∀ i < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)
  flag : low .W8 f = 0

/-- **From 1528 to the return.** The parts `pt` and the places `pl` are freed, and the output stays. -/
theorem deep_end {Sr : Nat} {xs : List K} {w out f : BitVec 64} {pt pl : BitVec 64 × Nat} {st : MachineState}
    (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hmore : RowsMore S σ0 T pool wp sc N n ps m0)
    (hW : ArmPre rt S σ0 N n ps xs w m0) (hj : DeepJoined k (n * ps.length) m0 out f pt pl st)
    (hs : Since rt S σ0 T pool wp cell sc m0 σ ls [pt, (out, 8 * (n * ps.length)), pl] W
      { m0 with dmem := st.data.dmem })
    (hWr : ∀ q, W q → InRange (reg m0 .rdi) 24 q ∨ InRange out (8 * (n * ps.length)) q)
    (hlive : ∀ b ∈ [pt, (out, 8 * (n * ps.length)), pl], b ∈ σ.live)
    (hline : ∀ b ∈ [pt, (out, 8 * (n * ps.length)), pl], ∀ i < T, b ≠ lineBlock (ls i))
    (hnew : ∀ b ∈ [pt, (out, 8 * (n * ps.length)), pl], ∀ i < b.2,
      σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i))
    (hne : pl ≠ pt ∧ (out, 8 * (n * ps.length)) ≠ pt ∧ (out, 8 * (n * ps.length)) ≠ pl) (h8 : out.toNat % 8 = 0)
    (hrows : KsAt st.data.dmem out (rowsOut N start n lane ps)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      RowsPostOff rt S σ0 T pool wp cell sc N start n lane ps m0 st'.data) st := by
  have hS : 608 ≤ S := by omega
  have hC := hW.ctx hS
  have hsz := hW.size
  have hrt0 : RtAt rt σ0 m0.dmem := ⟨hpre.2.2.1.2.1, hpre.2.2.1.2.2.1, hpre.2.2.1.2.2.2.2.1⟩
  have hla := hs.disp.1.2.1
  have hgot := hs.disp.1.2.2
  have hP2 := hs.disp.2.2.1
  -- the two freed blocks
  have hsubl : ∀ b ∈ [pt, pl], b ∈ [pt, (out, 8 * (n * ps.length)), pl] := fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · rw [List.mem_singleton.mp hb]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnewq : ∀ b ∈ [pt, (out, 8 * (n * ps.length)), pl], ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q :=
    fun b hb q hq => by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      exact hnew b hb i hi
  have hfr : ∀ q, InRegions [pt, pl] q → σ0.own q ∨ Unm m0 q := fun q ⟨b, hb, hq⟩ => hnewq b (hsubl b hb) q hq
  have hfrRt : ∀ q, InRegions [pt, pl] q → RtMem σ0 T sc.lines m0.dmem q := fun q hq => (hfr q hq).imp id .inl
  have hnl : ∀ b ∈ [pt, (out, 8 * (n * ps.length)), pl], b ∉ σ0.live := fun b hb hb0 => by
    have hbm := hrt0.2.1.2.2 b hb0
    have h0 := hbm.2.2.2.2.1
    exact (hnew b hb 0 h0).elim (hrt0.2.1.1 b hb0 0 h0) (not_none_of_some (hbm.1 0 h0))
  have hscr : ∀ q, scratch m0 S q → scratchRet m0 S q := fun q h => by
    unfold scratch at h
    unfold scratchRet
    unfold InRange at *
    omega
  -- the stack and the result are out of the runtime's reach
  have hstkRt : ∀ q, scratchRet m0 S q → ¬RtMem σ0 T sc.lines m0.dmem q := fun q hq hr => by
    obtain ⟨hm, ho⟩ := stack_ok hC hq
    rcases hr with hr | hr | ⟨i, hi, hr⟩
    · exact ho hr
    · exact not_none_of_some hm hr
    · exact hmore.dispatch.2.1 q (Ood.inScratch_regions hi (.inr hr)) hq
  have hresIn : (reg m0 .rdi, 24) ∈ objs ps xs.length w m0 := List.mem_cons_self
  have hresM : ∀ i < 24, Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi => hW.mine hS hresIn hi
  have hresNw : NoWrap (reg m0 .rdi) 24 := (hW.apart _ hresIn).1.1
  have hresRt : ∀ i < 24, ¬RtMem σ0 T sc.lines m0.dmem (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi hr => by
    obtain ⟨hm, ho, -, -⟩ := hresM i hi
    rcases hr with hr | hr | ⟨j, hj, hr⟩
    · exact ho hr
    · exact not_none_of_some hm hr
    · obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hscr, -, -⟩ := hpre
      exact hscr _ (Ood.inScratch_regions hj (.inr hr)) ⟨(reg m0 .rdi, 24), List.mem_append_left _ (by
        rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self), inRange_lt hi⟩
  -- the tail
  have hoRt : ∀ q, σ.own q → RtMem σ0 T sc.lines m0.dmem q := fun q hq => hs.rtMem (.inl hq)
  have hpt : pt ∈ σ.live := hlive _ List.mem_cons_self
  have hpl : pl ∈ σ.live := hlive _ (hsubl _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hvRt : ∀ q, (σ.own q ∨ InRegions [pt, pl] q) → RtMem σ0 T sc.lines m0.dmem q :=
    fun q hq => hq.elim (hoRt q) (hfrRt q)
  have hpreT : TailPre k rt S { σ with own := fun q => σ.own q ∨ InRegions [pt, pl] q } σ
      { m0 with dmem := st.data.dmem } out f (n * ps.length) pt pl st :=
    { pc := hj.pc
      al := hW.al
      mem := rfl
      df := hj.df
      rsp := hj.rsp
      rbp := hj.rbp
      r13 := hj.r13
      r14 := hj.r14
      r15 := hj.r15
      words := hj.words
      flag := hj.flag
      ctx := ⟨⟨hC.stk.1, hC.stk.2.1, fun i hi =>
          have hq : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := inRange_lt hi
          hs.kept _ (hstkRt _ hq) (stack_ok hC hq).1⟩,
        fun q hq ho => hstkRt q hq (hvRt q ho), hC.got, hS, fun a ha => absurd ha not_inRegions_nil⟩
      rt := ⟨hs.disp.1, fun a ha => .inl (.inl ha), fun _ _ hn => hn, rfl, rfl⟩
      resNw := hresNw
      res := fun i hi => ⟨hs.kept _ (hresRt i hi) (hresM i hi).1, fun ho => hresRt i hi (hvRt _ ho),
        (hresM i hi).2.2.1, not_inRegions_nil⟩
      resGot := (hW.apart _ hresIn).2.2
      ptLive := hpt
      plLive := hpl
      ne := hne.1
      ptOwn := fun i hi => .inr ⟨pt, List.mem_cons_self, inRange_ofNat hi (by have := (hla.2.2 _ hpt).2.2.2.1; omega)⟩
      plOwn := fun i hi => .inr ⟨pl, List.mem_cons_of_mem _ List.mem_cons_self,
        inRange_ofNat hi (by have := (hla.2.2 _ hpl).2.2.2.1; omega)⟩
      slot := fun i hi ho => by
        rcases ho with ho | ⟨b, hb, ho⟩
        · exact (hgot.1 "free" (by decide)).2.2 i hi ho
        · exact hgot.2.1 b (hlive b (hsubl b hb)) "free" (by decide) i hi ho }
  refine (tail_run hp hfree hSr (by omega) hpreT).mono fun st' hR => ?_
  obtain ⟨σ', hrt', hl'⟩ := hR.rt
  have hrsp0 : rspOf ({ m0 with dmem := st.data.dmem } : MachineData) = rspOf m0 := rfl
  refine ⟨hR.pc.trans (ProverX64V3Clmul.Runtime.retOf_congr rfl hj.ret), hR.rsp, ?_⟩
  -- the live blocks
  have hnd : σ.live.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hla.2.1
    rintro a b ha hb hab rfl
    have := (hla.2.2 a ha).2.2.2.2.1
    unfold Apart at hab
    omega
  have hmem : ∀ b, b ∈ σ'.live ↔ b ≠ pl ∧ b ≠ pt ∧ b ∈ σ.live := fun b => by
    rw [hl', (hnd.erase pt).mem_erase_iff, hnd.mem_erase_iff]
  have hnf : ∀ {b}, b ∉ [pt, pl] → b ∈ σ.live → b ∈ σ'.live := fun {b} hn hb =>
    (hmem b).mpr ⟨fun h => hn (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self),
      fun h => hn (by rw [h]; exact List.mem_cons_self), hb⟩
  have hlinesOk : ∀ i < T, lineBlock (ls i) ∈ σ.live → lineBlock (ls i) ∈ σ'.live := fun i hi hb =>
    hnf (fun hf => hline _ (hsubl _ hf) i hi rfl) hb
  have hsame : SameOutside st.data.dmem st'.data.dmem (fun p => σ.own p ∨ scratch m0 S p ∨
      (InRange (reg m0 .rdi) 24 p ∨ InRegions [pt, pl] p) ∨ (st.data.dmem.get? p).isNone) :=
    hR.same.mono fun q hq => by
      rcases hq with (hq | hq) | hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inr (.inl (.inr hq)))
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl (.inl hq)))
      · exact absurd hq not_inRegions_nil
      · exact .inr (.inr (.inr hq))
  have hown' : ∀ q, σ'.own q → σ.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions [pt, pl] q := fun q hq => by
    rcases hrt'.2 q hq with (h | h) | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  have hpost : RtPostRel rt S σ σ' (fun p => InRange (reg m0 .rdi) 24 p ∨ InRegions [pt, pl] p) (InRegions [pt, pl])
      { m0 with dmem := st.data.dmem } st'.data :=
    ⟨⟨hR.saved.regs, fun p hq hm => hR.saved.kept.off p hq hm⟩, hrt'.1.1, hrt'.1.2.1, hsame,
      fun q hq => (hown' q hq).imp id (Or.imp id .inr), hrt'.1.2.2, hrt'.threads⟩
  have hsafeB : ∀ q, Safe S σ0 T sc m0 q → ¬InRegions [pt, pl] q := fun q hq hin => hq.rt (hfrRt q hin)
  have hD : DispatchRt rt σ σ' pool wp cell T { sc with lines := ls } [pt, pl] ls
      { m0 with dmem := st.data.dmem } st'.data :=
    DispatchRt.of_rtPostRel_lines (sc := { sc with lines := ls }) hpost (fun _ h => h) hP2
      (fun q hq _ hbad => by
        have hsf := hs.reads_safe hpre hmore hq
        rcases hbad with h | h | h | h
        · exact hsf.rt (hoRt q h)
        · exact hsf.stack (hscr q h)
        · exact hsf.res h
        · exact hsafeB q hsf h)
      (fun q hq => by
        rcases hq with hq | ⟨i, hi, hq⟩
        · exact hsafeB q (hs.reads_safe hpre hmore (.inl (.inl hq)))
        · exact hsafeB q (tls_safe hpre hmore hi hq))
      (fun i h0 hi hf => by
        rw [hs.disp.2.2.2.2.2.2.2.2] at hf
        exact hnl _ (hsubl _ hf) ((hpre.2.2.2.1.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1)
      (fun b hb _ hf => hnf hf hb) (fun i hi _ hb => hlinesOk i hi hb)
      (fun b hb hn => absurd ((hmem b).mp hb).2.2 hn) hown'
      -- a worker's `WORKER_ID` is a thread's byte, safe
      fun q ⟨_, _, hi, hx⟩ hbad => by
        have hsf := tls_safe hpre hmore hi (.inr (.inl hx))
        rcases hbad with h | h | h
        · exact hsf.stack (hscr q h)
        · exact hsf.res h
        · exact hsafeB q hsf h
  have hS' := hs.step (W' := InRange (reg m0 .rdi) 24) (bs' := [(out, 8 * (n * ps.length))]) hrt0 hpre.2.2.2.1 rfl hD
    (fun q hq hm => hR.saved.kept.off q (fun h => hq (h.imp .inl id)) hm)
    (hsame.mono fun q hq => by
      rcases hq with hq | hq | (hq | hq) | hq
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inl hq)
      · exact .inr (.inr hq)
      · exact .inr (.inl hq)
      · exact .inl (.inr (.inr (.inl hq))))
    hfrRt (fun b hb => .inl (hnl b (hsubl b hb))) (fun b hb hor => by
      obtain ⟨h1, h2, h3⟩ := (hmem b).mp hb
      rcases hs.new b h3 hor with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd h h2
        rcases List.mem_cons.mp h with h | h
        · exact .inl (by rw [h]; exact List.mem_cons_self)
        · exact absurd (List.mem_singleton.mp h) h1
      · exact .inr h)
  have hoIn : (out, 8 * (n * ps.length)) ∈ [pt, (out, 8 * (n * ps.length)), pl] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have holive := hlive _ hoIn
  have hstkNo : ∀ q, scratchRet m0 S q → ¬InRange out (8 * (n * ps.length)) q := fun q hq hin =>
    hstkRt q hq ((hnewq _ hoIn q hin).imp id .inl)
  -- the output stays
  have hout : ∀ i < 8 * (n * ps.length), st'.data.dmem.get? (out + BitVec.ofNat 64 i) =
      st.data.dmem.get? (out + BitVec.ofNat 64 i) := fun i hi => hsame _ fun hbad => by
    have hin : InRange out (8 * (n * ps.length)) (out + BitVec.ofNat 64 i) := inRange_ofNat hi (by omega)
    rcases hbad with h | h | (h | ⟨b, hb, h⟩) | h
    · exact hla.1 _ holive i hi h
    · exact hstkNo _ (hscr _ h) hin
    · obtain ⟨j, hj, he⟩ := InRange.exists h
      rw [he] at hin
      exact hresRt j hj ((hnewq _ hoIn _ hin).imp id .inl)
    · refine live_not_both hla holive (hlive b (hsubl b hb)) (fun he => ?_) hin h
      rcases List.mem_cons.mp hb with hb | hb
      · exact hne.2.1 (he.trans hb)
      · exact hne.2.2 (he.trans (List.mem_singleton.mp hb))
    · exact not_none_of_some ((hla.2.2 _ holive).1 i hi) h
  refine (hS'.post (fun q hq => hq.elim (hWr q) .inl) hR.saved.regs hR.df hsz (hla.2.2 _ holive).2.2.1 h8
    (hnf (fun hf => ?_) holive) (.inl (hnl _ hoIn))
    (fun i hi => ⟨(hnew _ hoIn i hi).imp id .inl, fun hq => hstkNo _ hq (inRange_ofNat hi (by omega))⟩)
    ⟨hrows.1, fun j hj => ?_⟩ hR.cap hR.ptr hR.len).2 (hline _ hoIn)
  · rcases List.mem_cons.mp hf with h | h
    · exact hne.2.1 h
    · exact hne.2.2 (List.mem_singleton.mp h)
  · rw [hout j (by rwa [Twiddle.length_flatMap_toBytes, length_rowsOut] at hj)]
    exact hrows.2 j hj

end

end

end ProverAsm.Commit.X64.Rows
