pub mod m {
    pub fn dup<T: Clone>(x: &T) -> T {
        x.clone()
    }

    pub fn via_generic(v: &Vec<u64>) -> Vec<u64> {
        dup(v)
    }

    pub fn collect_range(n: u64) -> Vec<u64> {
        (0..n).collect()
    }

    #[derive(Clone)]
    pub struct S {
        pub v: Vec<u64>,
    }

    pub fn clone_struct(s: &S) -> S {
        s.clone()
    }

    pub trait Make {
        fn make(n: usize) -> Vec<u64>;
    }

    impl Make for u64 {
        fn make(n: usize) -> Vec<u64> {
            Vec::with_capacity(n)
        }
    }

    pub fn via_trait(n: usize) -> Vec<u64> {
        <u64 as Make>::make(n)
    }

    pub fn clone_vec(v: &Vec<u64>) -> Vec<u64> {
        v.clone()
    }
}
