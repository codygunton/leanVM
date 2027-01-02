// The flat inputs of the three standard traces (`guests.sh`). It follows `roundtrip.rs`, whose encoder it uses.

fn save(name: &str, f: &Flat, rate: usize) {
    let mut names = f.name_bytes.clone();
    names.resize(names.len().next_multiple_of(8), 0);
    let names: Vec<u64> = names.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    let areas = [
        (&f.instructions, f.instructions.len() / INSTRUCTION_WORDS),
        (&f.hints, f.hints.len() / HINT_WORDS),
        (&f.arm_sizes, f.arm_sizes.len()),
        (&names, f.name_bytes.len()),
        (&f.name_lengths, f.name_lengths.len()),
        (&f.streams, f.streams.len() / 2),
        (&f.entries, f.entries.len()),
        (&f.values, f.values.len() / 3),
    ];
    let (mut head, mut body) = (vec![0u64; 24], Vec::<u64>::new());
    for (i, (v, n)) in areas.into_iter().enumerate() {
        head[2 * i] = if v.is_empty() { 0 } else { 8 * (24 + body.len()) as u64 };
        head[2 * i + 1] = n as u64;
        body.extend(v);
    }
    head[16] = f.main_frame;
    head[17..23].copy_from_slice(&f.public_input);
    head[23] = rate as u64;
    head.extend(body);
    let bytes: Vec<u8> = head.iter().flat_map(|w| w.to_le_bytes()).collect();
    std::fs::write(format!("{}/{name}.flat", std::env::var("OUT").unwrap()), bytes).unwrap();
}

/// `ONLY=a,b` writes these inputs alone.
fn wanted(name: &str) -> bool {
    std::env::var("ONLY").map_or(true, |o| o.split(',').any(|x| x == name))
}

fn small(name: &str, witness: Witness, rate: usize) {
    if !wanted(name) {
        return;
    }
    let src = std::fs::read_to_string(format!("{}/{name}.py", std::env::var("GUESTS").unwrap())).unwrap();
    let elt = |v: u64| F192 { c0: v, c1: 0, c2: 0 };
    let compiled = compile(&parse(&src).unwrap());
    save(name, &Flat::new(&compiled, &witness, [elt(5), elt(6)]), rate);
}

#[test]
fn guests() {
    let elt = |v: u64| F192 { c0: v, c1: 0, c2: 0 };
    // GEN ** j is the polynomial x ** j
    small("plain", vec![("w".into(), (0..40u64).map(|i| vec![elt(1 << (i * 5 % 4)), elt(3 * i + 1)]).collect())], 1);
    small("plain160", vec![("w".into(), (0..160u64).map(|i| vec![elt(1 << (i * 5 % 4)), elt(3 * i + 1)]).collect())], 1);
    small("keccak", vec![("w".into(), (0..64u64).map(|i| (0..4).map(|j| elt(100 * i + j)).collect()).collect())], 2);
    let tables = |i: u64| vec![elt(1 << (i * 5 % 4)), elt(3 * i + 1), elt(100 * i + 2), elt(100 * i + 3)];
    small("tables", vec![("w".into(), (0..64u64).map(tables).collect())], 4);
    if !wanted("recursion") {
        return;
    }

    // the aggregation guest: a leaf with signatures of both kinds, and a node over it with three more
    dispatch::TieredProver::init();
    let sign = |k: std::ops::Range<u8>| k.map(|k| {
        let key = [k; lean_sphincs::SECRET_KEY_LEN];
        let message = [k; lean_sphincs::MESSAGE_LEN];
        (lean_sphincs::key_gen(&key), message, lean_sphincs::sign(&key, &message))
    }).collect::<Vec<_>>();
    // 24 leanXMSS signatures: a loop over them is long enough to run as segments
    let keys: Vec<_> = (0..4u8).map(|k| lean_xmss::LeanXmssExpandedSecretKey::pruned(&[k; lean_xmss::SECRET_KEY_LEN], 4).unwrap()).collect();
    let xmss = (0..24u8).map(|i| {
        let (key, message) = (&keys[usize::from(i % 4)], [i / 4; lean_xmss::MESSAGE_LEN]);
        (key.public_key(), message, lean_xmss::sign(key, &message, u32::from(i / 4)))
    });
    let node = |children: &[_], xmss, keys| aggregation::aggregate(children, xmss, sign(keys), None, aggregation::OutputClaims::All, 1).unwrap();
    let (claims, proof, _) = node(&[], vec![], 0..1);
    node(&[(claims, proof)], xmss.collect(), 1..4);
    let (witness, public, _) = aggregation::CAPTURED.lock().unwrap().take().unwrap();
    let witness: Witness = witness.into_iter().map(|(n, es)| (n, es.into_iter().map(|e| e.into_iter().map(from_scalar).collect()).collect())).collect();
    save("recursion", &Flat::new(aggregation::unified_guest(), &witness, public.map(from_scalar)), 3);
}
