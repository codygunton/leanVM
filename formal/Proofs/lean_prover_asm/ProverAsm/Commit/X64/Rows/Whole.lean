module

public import ProverAsm.Commit.X64.Rows.WholeLoop
public import ProverAsm.Commit.X64.Ood.Eval
public import ProverAsm.Runtime.DispatchRt
public import ProverX64V3Clmul.Runtime.Publish

/-!
# `rows` of a codeword kept whole meets its contract

**`rows_whole`**: from the entry of `rows` with a codeword of tag 0, the code reaches its return with `RowsPostOff`, or a
stop entry. The arm does not dispatch, and it allocates one block. So the pool, the workers' scratches and their lines
are as before (`Ret.dispatchRt`), and the block is the result's (`Ret.words`: its words are the rows, in order).
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)

set_option Elab.async false

@[expose] public section

/-! ## The rows as words -/

/-- The rows of the positions `ps`, in order. -/
def rowsOut (N start n : Nat) (lane : Nat → Array K) (ps : List Nat) : List K :=
  ps.flatMap fun q ↦ (List.range n).map fun l ↦ codewordAt N start lane q l

theorem length_rowsOut {N start n : Nat} {lane : Nat → Array K} : ∀ ps : List Nat,
    (rowsOut N start n lane ps).length = n * ps.length
  | [] => by simp [rowsOut]
  | q :: ps => by
    have := length_rowsOut (N := N) (start := start) (n := n) (lane := lane) ps
    simp only [rowsOut, List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.length_cons] at this ⊢
    rw [this, Nat.mul_succ, Nat.add_comm]

theorem getD_rowsOut {N start n : Nat} {lane : Nat → Array K} {l : Nat} (hl : l < n) : ∀ (ps : List Nat) (i : Nat),
    i < ps.length → (rowsOut N start n lane ps).getD (i * n + l) 0 = codewordAt N start lane (ps.getD i 0) l
  | [], i, hi => absurd hi (Nat.not_lt_zero i)
  | q :: ps, 0, _ => by
    rw [rowsOut, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hl)]
    simp [hl]
  | q :: ps, i + 1, hi => by
    have h := getD_rowsOut (N := N) (start := start) (lane := lane) hl ps i (by simpa using hi)
    rw [List.getD_eq_getElem?_getD] at h ⊢
    rw [rowsOut, List.flatMap_cons, List.getElem?_append_right (by simp [Nat.add_mul]; omega),
      show (i + 1) * n + l - ((List.range n).map fun l ↦ codewordAt N start lane q l).length = i * n + l by
        simp [Nat.add_mul]; omega]
    exact h

theorem getD_codeWords {N start n : Nat} {lane : Nat → Array K} {q l : Nat} (hq : q < 2 ^ N) (hl : l < n) :
    (codeWords N start n lane).getD (q * n + l) 0 = codewordAt N start lane q l := by
  have h : (q + 1) * n ≤ 2 ^ N * n := Nat.mul_le_mul_right n hq
  rw [Nat.add_mul, Nat.one_mul] at h
  rw [List.getD_eq_getElem?_getD, codeWords, List.getElem?_ofFn, dite_eq_left (by omega)]
  simp only [Option.getD_some]
  rw [Nat.mul_comm q n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hl]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N start n : Nat} {σ0 : RtState} {ps : List Nat} {w : BitVec 64}
  {m0 : MachineData} {lane : Nat → Array K} {st : MachineState}

/-- **The filled buffer holds the rows.** -/
theorem Filled.words (hW : Whole rt S σ0 N n ps (codeWords N start n lane) w m0) {p : BitVec 64} {d : DataMem}
    (hnw : NoWrap p (8 * (n * ps.length))) (h : Filled m0 w ps n p ps.length d) :
    KsAt d p (rowsOut N start n lane ps) := by
  have hn0 := hW.n0
  refine ⟨by rw [length_rowsOut]; exact hnw, fun j hj => ?_⟩
  have hj' : j < 8 * (n * ps.length) := by rwa [Twiddle.length_flatMap_toBytes, length_rowsOut] at hj
  have hi : j / (8 * n) < ps.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_assoc]; exact hj')
  have hr : j % (8 * n) < 8 * n := Nat.mod_lt _ (by omega)
  have hl : j % (8 * n) / 8 < n := by omega
  have hq : ps.getD (j / (8 * n)) 0 < 2 ^ N := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact hW.lt _ (List.getElem_mem hi)
  generalize hqd : ps.getD (j / (8 * n)) 0 = q at hq
  have hdm : 8 * n * (j / (8 * n)) + j % (8 * n) = j := Nat.div_add_mod j (8 * n)
  have ej : j = 8 * (j / (8 * n) * n + j % (8 * n) / 8) + j % (8 * n) % 8 := by
    rw [Nat.mul_assoc, Nat.mul_comm n] at hdm
    omega
  have hql : (q + 1) * n ≤ 2 ^ N * n := Nat.mul_le_mul_right n hq
  have hil : (j / (8 * n) + 1) * n ≤ ps.length * n := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul, Nat.one_mul] at hql hil
  have hlen := hW.len
  have hsrc : srcOf ps n j = 8 * (q * n + j % (8 * n) / 8) + j % (8 * n) % 8 := by
    rw [srcOf, hqd]
    omega
  have hw := hW.words.2 (8 * (q * n + j % (8 * n) / 8) + j % (8 * n) % 8) (by
    rw [Twiddle.length_flatMap_toBytes]; omega)
  have e1 := Twiddle.getElem?_flatMap_toBytes (codeWords N start n lane) (q * n + j % (8 * n) / 8) (j % (8 * n) % 8)
    (by omega) (Nat.mod_lt _ (by decide))
  have e2 := Twiddle.getElem?_flatMap_toBytes (rowsOut N start n lane ps) (j / (8 * n) * n + j % (8 * n) / 8)
    (j % (8 * n) % 8) (by rw [length_rowsOut, Nat.mul_comm n]; omega) (Nat.mod_lt _ (by decide))
  rw [getD_codeWords hq hl] at e1
  rw [getD_rowsOut hl ps _ hi, hqd, ← ej] at e2
  rw [h j (by rw [Nat.mul_comm ps.length]; exact hj'), hsrc, hw, ← List.getElem?_eq_getElem, e1, ← e2,
    List.getElem?_eq_getElem hj]

/-! ## The pool -/

section
variable {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K}

/-- A byte of the pool or of the threads: data memory that the arm leaves alone. -/
theorem Ret.get (h : Ret rt S σ0 n ps w m0 st) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome) (ho : ¬σ0.own q)
    (hs : ¬scratchRet m0 S q) (hr : ¬InRange (reg m0 .rdi) 24 q) (hstk : StackOk m0 S) :
    st.data.dmem.get? q = m0.dmem.get? q := h.same q (by
  rintro (h | h | h | h | h)
  · exact ho h
  · refine hs ?_
    have h1 := hstk.1
    have h2 := hstk.2.1
    unfold scratch at h
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub h1]; omega)] at h ⊢
    omega
  · exact hr h
  · exact not_inRegions_nil h
  · exact not_none_of_some hm h)

/-- **What the pool reads is as before the call.** -/
theorem Ret.reads (h : Ret rt S σ0 n ps w m0 st) (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hmore : RowsMore S σ0 T pool wp sc N n ps m0) {q : BitVec 64}
    (hq : PoolReads pool wp T cell sc.tbs sc.off m0.dmem q) : st.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨-, -, hrt, hP, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hscr, -, hsh⟩ := hpre
  have hm := PoolReady.reads_mapped hP hq
  have hin : ∀ {q}, InRange (reg m0 .rdi) 24 q →
      InRegions (rowsRegions m0 msg.length ps.length ev tb N ++ Statement.tableRegions runLayersTables) q := fun h =>
    ⟨(reg m0 .rdi, 24), List.mem_append_left _ (by
      rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self), h⟩
  rcases hq with hq | ⟨i, hi, hq⟩
  · obtain ⟨h1, h2, -, h4⟩ := hsh.2.2.2.1 q (.inl hq)
    refine h.get hm h2 h1 (fun hr => h4 ?_) hrt.1
    obtain ⟨r, hr, hx⟩ := hin hr
    exact ⟨r, List.mem_append_right _ hr, hx⟩
  · have hr : InRegions (sc.regions T) q := Ood.inScratch_regions hi (.inl hq)
    exact h.get hm (PoolReady.tlsByte hP hi (.inl hq)).2 (hmore.dispatch.2.1 q hr) (fun hx => hscr q hr (hin hx)) hrt.1

/-- **A worker's `WORKER_ID` keeps its value**: it is a worker's byte (`WorkerMem`), in none of the call's regions. -/
theorem Ret.ids (h : Ret rt S σ0 n ps w m0 st) (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    {q : BitVec 64} (hq : IdMem T sc.tbs q) : st.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨-, -, hrt, hP, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsh⟩ := hpre
  obtain ⟨i, -, hi, hx⟩ := hq
  obtain ⟨h1, h2, -, h4⟩ := hsh.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))
  refine h.get (PoolReady.tlsByte hP hi (.inr (.inl hx))).1 h2 h1 (fun hr => h4 ?_) hrt.1
  obtain ⟨r, hr, hx⟩ : InRegions (rowsRegions m0 msg.length ps.length ev tb N ++
      Statement.tableRegions runLayersTables) q :=
    ⟨(reg m0 .rdi, 24), List.mem_append_left _ (by
      rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self), hr⟩
  exact ⟨r, List.mem_append_right _ hr, hx⟩

omit [Host] in
/-- **`RowsPost`, its block no line of a scratch**: a later call that frees the block takes none of the workers' lines. -/
def RowsPostOff [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (N start n : Nat)
    (lane : Nat → Array K) (ps : List Nat) (m m' : MachineData) : Prop :=
  ∃ σ' lines' ptr cap, DispatchPostAt rt S σ σ' pool wp cell T sc
      (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange ptr (8 * cap) p) m.dmem lines' m m' ∧
    VecKAt m'.dmem (reg m .rdi) ptr (rowsOut N start n lane ps) ∧ UsizeAt m'.dmem (reg m .rdi) cap ∧
    FreshD S σ σ' T sc.lines m m' ptr (8 * cap) ∧ ∀ i < T, (ptr, 8 * cap) ≠ lineBlock (lines' i)

omit [Host] in
theorem RowsPostOff.rows [Kraken.Labels] {m m' : MachineData} (h : RowsPostOff rt S σ0 T pool wp cell sc N start n lane ps m m') :
    RowsPost rt S σ0 T pool wp cell sc N start n lane ps m m' :=
  let ⟨σ', lines', p, cap, h1, h2, h3, h4, _⟩ := h
  ⟨σ', p, cap, ⟨lines', h1⟩, h2, h3, h4⟩

/-- **The result meets the contract.** -/
theorem Ret.post (h : Ret rt S σ0 n ps w m0 st) (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hmore : RowsMore S σ0 T pool wp sc N n ps m0) (hS : 608 ≤ S)
    (hW : Whole rt S σ0 N n ps (codeWords N start n lane) w m0) :
    RowsPostOff rt S σ0 T pool wp cell sc N start n lane ps m0 st.data := by
  have hP := hpre.2.2.2.1
  obtain ⟨p, ⟨hp0, hp8, σ, hrt, hlive, hnb⟩, hfill, w0, w8, w16⟩ := h.buf
  have hsz := hW.size
  have hpos : 0 < 8 * (n * ps.length) := Nat.mul_pos (by decide) (Nat.mul_pos hW.n0 hW.ps0)
  -- a byte that was data memory and not the runtime's is in no new block
  have hold : ∀ {q}, (m0.dmem.get? q).isSome → ¬σ0.own q → ¬InRange p (8 * (n * ps.length)) q :=
    fun hm ho hin => by
      obtain ⟨j, hj, rfl⟩ := InRange.exists hin
      exact (hnb.2.2 j hj).1.elim ho (not_none_of_some hm)
  have hnew : ∀ b ∈ σ.live, b ∉ σ0.live → b = (p, 8 * (n * ps.length)) := fun b hb hnb => by
    rw [hlive] at hb
    exact (List.mem_cons.mp hb).resolve_right hnb
  have hsub : ∀ b ∈ σ0.live, b ∈ σ.live := fun b hb => by rw [hlive]; exact List.mem_cons_of_mem _ hb
  have hsaved : SavedOff (RtMem σ0 T sc.lines m0.dmem) m0 st.data := dispatch_saved h.saved fun _ h => .inl h
  have hkeep : ∀ q, (m0.dmem.get? q).isSome → ¬σ0.own q → (st.data.dmem.get? q).isSome := fun q hm ho =>
    h.saved.kept.off q (fun hr => ho hr) hm
  have hreads := fun q hq => h.reads hpre hmore (q := q) hq
  have hP' : PoolReady σ T pool wp cell sc st.data.dmem :=
    PoolReady.of_agree_lines hP hrt.threads hrt.1.2.1
      (fun i hi q hq => hkeep q (PoolReady.tlsByte hP hi (.inr hq)).1 (PoolReady.tlsByte hP hi (.inr hq)).2)
      (fun q hq _ => hreads q hq) (fun _ _ _ hb => hsub _ hb) (fun b hb _ => hsub b hb)
      (fun q _ ho => hrt.2 q ho) (fun b hb => by
        by_cases hb0 : b ∈ σ0.live
        · exact .inl hb0
        · refine .inr fun i hi q hq hin => ?_
          rw [hnew b hb hb0] at hin
          exact hold (PoolReady.tlsByte hP hi hq).1 (PoolReady.tlsByte hP hi hq).2 hin)
      fun q hq => h.ids hpre hq
  have hbytes : ∀ q, InRange p (8 * (n * ps.length)) q → RtMem σ0 T sc.lines m0.dmem q := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := InRange.exists hq
    exact (hnb.2.2 j hj).1.imp id .inl
  have hD : DispatchRt rt σ0 σ pool wp cell T sc [] sc.lines m0 st.data := by
    refine ⟨hrt.1, fun b hb _ _ => hsub b hb, hP', fun q hq => ?_, fun i hi q hq => .inl (.inr (.inr ⟨i, hi, hq⟩)),
      fun b hb hnb q hq => ?_, fun q hq => (hrt.2 q hq).imp_right .inl, hrt.threads⟩
    · exact .inl ((ProverX64V3Clmul.Runtime.poolMem_congr_of (fun hT _ hq =>
        hreads _ (.inl (.inl ⟨hT, .inr (.inl hq)⟩))) q).mp hq)
    · rw [hnew b hb hnb] at hq
      exact .inl (hbytes q hq)
  have hsame : SameOutside m0.dmem st.data.dmem (fun q ↦ (DispatchMem S σ0 pool wp T sc m0 q ∧
      ¬NewLive σ0 σ T sc.lines sc.lines q) ∨ InRange (reg m0 .rdi) 24 q ∨ InRange p (8 * (n * ps.length)) q) := by
    intro q hq
    by_cases hin : InRange p (8 * (n * ps.length)) q
    · exact absurd (.inr (.inr hin)) hq
    have hno : ¬NewLive σ0 σ T sc.lines sc.lines q := fun ⟨b, hb, h1, h2, h3⟩ => by
      by_cases hb0 : b ∈ σ0.live
      · obtain ⟨i, hi, he⟩ := h1.resolve_left (not_not_intro hb0)
        exact h2 i hi he
      · rw [hnew b hb hb0] at h3
        exact hin h3
    refine h.same q fun hc => hq ?_
    rcases hc with hc | hc | hc | hc | hc
    · exact .inl ⟨.inr (.inl hc), hno⟩
    · exact .inl ⟨.inl hc, hno⟩
    · exact .inr (.inl hc)
    · exact absurd hc not_inRegions_nil
    · exact .inl ⟨.inr (.inr (.inl hc)), hno⟩
  have hlen : (rowsOut N start n lane ps).length = n * ps.length := length_rowsOut ps
  refine ⟨σ, sc.lines, p, n * ps.length, ⟨hD, hsaved, h.df, hsame⟩,
    ⟨⟨n * ps.length, w0, w8, ?_, ?_, by omega, hp0, hp8⟩, Filled.words hW hnb.2.1 hfill⟩, w0,
    ⟨?_, by rw [hlive]; exact List.mem_cons_self, .inl fun hb => ?_⟩, fun i hi he => ?_⟩
  · show UsizeAt _ _ (rowsOut N start n lane ps).length
    rw [hlen]; exact w16
  · show (rowsOut N start n lane ps).length ≤ _
    rw [hlen]
  · have hh := handed_of (hW.ctx hS) hnb (Kept.refl _)
    exact ⟨hh.1, hh.2.1, fun i hi => ⟨(hh.2.2 i hi).1.imp id (Or.imp id False.elim), (hh.2.2 i hi).2⟩⟩
  · have hla := hW.rtPre.2.2.1
    have hj := (hnb.2.2 0 hpos).1
    exact hj.elim (hla.1 _ hb 0 hpos) (not_none_of_some ((hla.2.2 _ hb).1 0 hpos))
  · have hb : lineBlock (sc.lines i) ∈ σ0.live := (hP.1.2.2.2.1 i hi).2.1 (by
      have h0 := congrArg Prod.snd he
      unfold lineBlock lineBytes at h0
      simp only at h0; omega)
    rw [← he] at hb
    have hla := hW.rtPre.2.2.1
    exact (hnb.2.2 0 hpos).1.elim (hla.1 _ hb 0 hpos) (not_none_of_some ((hla.2.2 _ hb).1 0 hpos))

/-- **`rows` of a codeword kept whole.** -/
theorem rows_whole (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hmore : RowsMore S σ0 T pool wp sc N n ps m0) (h0 : UsizeAt m0.dmem (reg m0 .rdx) 0) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      RowsPostOff rt S σ0 T pool wp cell sc N start n lane ps m0 st.data) ∨ AllocAbort st) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨w, hW⟩ := Whole.of_pre hpre hmore h0
  exact Eventually.mono (whole_run hp hmal hcpy hSr hW) fun st h => h.imp_left fun h =>
    ⟨h.pc, h.rsp, h.post hpre hmore (by omega) hW⟩

end

end

end

#guard_axioms rows_whole

end ProverAsm.Commit.X64.Rows
